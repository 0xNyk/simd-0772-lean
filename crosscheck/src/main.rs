//! Differential harness: replay Lean conformance vectors against
//! 0xNyk/simd-0772-verifier v0.2.0 (ec45f9b6).

use serde_json::{json, Value};
use simd_0772_verifier::crypto::{MlDsa44Keypair, ML_DSA_44_SIG_LEN};
use simd_0772_verifier::error::{ReassemblyError, RegistrationError, VerifyError, WireError};
use simd_0772_verifier::reassembly::{PeerMap, VoteReassembler};
use simd_0772_verifier::registration::{decode_unregister, RegisterMlDsa44PubkeyIx, RegistrationPdaData};
use simd_0772_verifier::verifier::{
    exclude_shared_keys, verify_direct_proof, AdmittedValidator, CrossEpochFinalityTracker, EpochRecord,
};
use simd_0772_verifier::wire::{BlockId, Identity, PqfVote, VoteAccount};

fn hex_decode(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}
fn hex_encode(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn acct(id: u64) -> VoteAccount {
    [id as u8; 32]
}
fn peer(id: u64) -> Identity {
    [(255 - id) as u8; 32]
}
fn seed(tag: u64) -> [u8; 32] {
    let mut s = [0u8; 32];
    for (i, b) in s.iter_mut().enumerate() {
        *b = (tag as u8).wrapping_mul(31).wrapping_add(i as u8);
    }
    s
}
fn kp(tag: u64) -> MlDsa44Keypair {
    MlDsa44Keypair::from_seed(seed(tag))
}

fn reg_err(e: &RegistrationError) -> &'static str {
    match e {
        RegistrationError::InstructionTooShort { .. } => "InstructionTooShort",
        RegistrationError::InvalidInstructionDiscriminant { .. } => "InvalidInstructionDiscriminant",
        RegistrationError::InvalidProofOfPossession => "InvalidProofOfPossession",
        RegistrationError::InvalidPdaLength { .. } => "InvalidPdaLength",
        RegistrationError::InvalidPdaDiscriminant(_) => "InvalidPdaDiscriminant",
        RegistrationError::InvalidPublicKey(_) => "InvalidPublicKey",
    }
}
fn wire_err(e: &WireError) -> &'static str {
    match e {
        WireError::HeaderTooShort { .. } => "HeaderTooShort",
        WireError::UnsupportedVersion(_) => "UnsupportedVersion",
        WireError::InvalidChunkIndex(_) => "InvalidChunkIndex",
        WireError::InvalidDatagramLength { .. } => "InvalidDatagramLength",
        WireError::ShredVersionMismatch { .. } => "ShredVersionMismatch",
    }
}
fn reasm_err(e: &ReassemblyError) -> String {
    match e {
        ReassemblyError::Wire(w) => wire_err(w).to_string(),
        ReassemblyError::UnknownPeer { .. } => "UnknownPeer".into(),
        ReassemblyError::ConflictingChunk { .. } => "ConflictingChunk".into(),
        ReassemblyError::BufferFull { .. } => "BufferFull".into(),
    }
}
fn verify_err(e: &VerifyError) -> &'static str {
    match e {
        VerifyError::MissingEpochRecord { .. } => "MissingEpochRecord",
        VerifyError::SlotOutsideEpoch { .. } => "SlotOutsideEpoch",
        VerifyError::ZeroTotalStake { .. } => "ZeroTotalStake",
        VerifyError::InsufficientCurrentEpochStake { .. } => "InsufficientCurrentEpochStake",
        VerifyError::InsufficientNextEpochStake { .. } => "InsufficientNextEpochStake",
        VerifyError::EpochBeforeActivation { .. } => "EpochBeforeActivation",
        VerifyError::InconsistentVoteTarget => "InconsistentVoteTarget",
        VerifyError::ConflictingSlotProof { .. } => "ConflictingSlotProof",
    }
}

fn record(r: &Value) -> EpochRecord {
    let epoch = r["epoch"].as_u64().unwrap();
    let start = r["start"].as_u64().unwrap();
    let stop = r["stop"].as_u64().unwrap();
    let entries = r["entries"].as_array().unwrap().iter().map(|e| AdmittedValidator {
        vote_account: acct(e["account"].as_u64().unwrap()),
        stake: e["stake"].as_u64().unwrap(),
        public_key: kp(e["key"].as_u64().unwrap()).public.clone(),
    });
    EpochRecord::new(epoch, start..stop, entries)
}

fn block_bytes(b: u64) -> BlockId {
    [b as u8; 32]
}

/// Build a vote. If `valid` is false the signature is corrupted.
/// The vote is signed with key seed `key` over (slot, block).
fn mk_vote(v: &Value) -> PqfVote {
    let slot = v["slot"].as_u64().unwrap();
    let block = block_bytes(v["block"].as_u64().unwrap());
    let mut sig = kp(v["key"].as_u64().unwrap()).sign_pqf_vote(slot, &block, seed(7));
    if !v["valid"].as_bool().unwrap() {
        sig[0] ^= 0xff;
    }
    PqfVote { slot, block_id: block, vote_account: acct(v["account"].as_u64().unwrap()), signature: sig }
}

fn main() {
    let path = std::env::args().nth(1).unwrap_or("../vectors/conformance.json".into());
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let mut total = 0;
    let mut matched = 0;
    let mut diverged = 0;
    let mut rows = Vec::new();
    for v in doc["vectors"].as_array().unwrap() {
        let id = v["id"].as_str().unwrap();
        let kind = v["kind"].as_str().unwrap();
        let (rust, lean, note) = match kind {
            "register_ix" => {
                let data = hex_decode(v["data"].as_str().unwrap());
                let r = match RegisterMlDsa44PubkeyIx::decode(&data) {
                    Ok(ix) => json!({"ok": true, "value": hex_encode(&[&ix.public_key[..], &ix.proof_of_possession[..]].concat())}),
                    Err(e) => json!({"ok": false, "error": reg_err(&e)}),
                };
                (r, v["lean"].clone(), "")
            }
            "unregister_ix" => {
                let data = hex_decode(v["data"].as_str().unwrap());
                let r = match decode_unregister(&data) {
                    Ok(()) => json!({"ok": true, "value": null}),
                    Err(e) => json!({"ok": false, "error": reg_err(&e)}),
                };
                (r, v["lean"].clone(), "")
            }
            "pda" => {
                let data = hex_decode(v["data"].as_str().unwrap());
                let r = match RegistrationPdaData::decode(&data) {
                    Ok(p) => json!({"ok": true, "value": hex_encode(&p.public_key)}),
                    Err(e) => json!({"ok": false, "error": reg_err(&e)}),
                };
                (r, v["lean"].clone(), "")
            }
            "chunk" => {
                let d = hex_decode(v["datagram"].as_str().unwrap());
                let sv = v["expected_shred_version"].as_u64().unwrap() as u16;
                let r = match simd_0772_verifier::wire::PqfVoteChunk::decode(&d, sv) {
                    Ok(c) => json!({"ok": true, "value": {"chunk_index": c.chunk_index, "slot": c.slot, "payload": hex_encode(&c.signature_chunk)}}),
                    Err(e) => json!({"ok": false, "error": wire_err(&e)}),
                };
                (r, v["lean"].clone(), "")
            }
            "reassembly_sequence" => {
                let mut peers = PeerMap::default();
                for m in v["maps"].as_array().unwrap() {
                    let ps = m["peers"].as_array().unwrap().iter().map(|p| {
                        let id = p.as_u64().unwrap();
                        (peer(id), acct(id))
                    });
                    peers.insert_epoch(m["start"].as_u64().unwrap()..m["stop"].as_u64().unwrap(), ps);
                }
                let mut ra = VoteReassembler::new(50093, v["max_per_voter"].as_u64().unwrap() as usize);
                let mut outs = Vec::new();
                for s in v["steps"].as_array().unwrap() {
                    let d = hex_decode(s["datagram"].as_str().unwrap());
                    let p = peer(s["peer"].as_u64().unwrap());
                    outs.push(match ra.ingest_datagram(&peers, &p, &d) {
                        Ok(None) => json!({"status": "pending"}),
                        Ok(Some(vote)) => json!({"status": "complete", "slot": vote.slot, "vote_account": hex_encode(&vote.vote_account), "signature": hex_encode(&vote.signature)}),
                        Err(e) => json!({"status": "error", "error": reasm_err(&e)}),
                    });
                }
                (Value::Array(outs), v["lean"].clone(), "")
            }
            "admission" => {
                let cs: Vec<AdmittedValidator> = v["eligible"].as_array().unwrap().iter().map(|c| AdmittedValidator {
                    vote_account: acct(c["account"].as_u64().unwrap()),
                    stake: c["stake"].as_u64().unwrap(),
                    public_key: kp(c["key"].as_u64().unwrap()).public.clone(),
                }).collect();
                let out: Vec<Value> = exclude_shared_keys(cs).iter().map(|c| json!(c.vote_account[0])).collect();
                (Value::Array(out), v["lean"].clone(), "")
            }
            "direct_proof" => {
                let e = record(&v["epoch"]);
                let e1 = record(&v["next"]);
                let votes: Vec<PqfVote> = v["votes"].as_array().unwrap().iter().map(mk_vote).collect();
                let stake_of = |rec: &Value, acct_id: u64| -> u64 {
                    rec["entries"].as_array().unwrap().iter()
                        .find(|en| en["account"].as_u64().unwrap() == acct_id)
                        .map(|en| en["stake"].as_u64().unwrap())
                        .unwrap_or(0)
                };
                let r = match verify_direct_proof(&e, &e1, v["slot"].as_u64().unwrap(), block_bytes(v["block"].as_u64().unwrap()), &votes) {
                    Ok(p) => json!({
                        "ok": true,
                        "epoch": p.epoch,
                        "slot": p.slot,
                        "block": p.block_id[0],
                        "signer_count": p.valid_signer_count,
                        "current_epoch_stake": p.current_epoch_stake.to_string(),
                        "current_epoch_total": p.current_epoch_total.to_string(),
                        "next_epoch_stake": p.next_epoch_stake.to_string(),
                        "next_epoch_total": p.next_epoch_total.to_string(),
                    }),
                    Err(err) => json!({"ok": false, "error": verify_err(&err)}),
                };
                // Rust v0.2.0 does not return the signer accounts. Compare every
                // field it does return, and check that the stake sums of the
                // exact Lean signer list equal the Rust stake tallies.
                let lg = &v["lean_guarded"];
                let lean = if lg["ok"].as_bool().unwrap() {
                    let mut signers: Vec<u64> = lg["signers"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
                    signers.sort_unstable();
                    let se: u128 = signers.iter().map(|a| stake_of(&v["epoch"], *a) as u128).sum();
                    let sn: u128 = signers.iter().map(|a| stake_of(&v["next"], *a) as u128).sum();
                    let te: u128 = v["epoch"]["entries"].as_array().unwrap().iter().map(|en| en["stake"].as_u64().unwrap() as u128).sum();
                    let tn: u128 = v["next"]["entries"].as_array().unwrap().iter().map(|en| en["stake"].as_u64().unwrap() as u128).sum();
                    json!({
                        "ok": true,
                        "epoch": v["epoch"]["epoch"],
                        "slot": v["slot"],
                        "block": v["block"],
                        "signer_count": signers.len(),
                        "signers": signers,
                        "current_epoch_stake": se.to_string(),
                        "current_epoch_total": te.to_string(),
                        "next_epoch_stake": sn.to_string(),
                        "next_epoch_total": tn.to_string(),
                    })
                } else { lg.clone() };
                // Drop the Lean-only signer list before equality, after using it for stakes.
                let lean_cmp = if lean["ok"].as_bool() == Some(true) {
                    let mut o = lean.clone();
                    o.as_object_mut().unwrap().remove("signers");
                    o
                } else { lean.clone() };
                (r, lean_cmp, "")
            }
            "tracker_sequence" => {
                let mut t = CrossEpochFinalityTracker::new(v["activation"].as_u64().unwrap());
                let recs: Vec<(u64, EpochRecord)> = v["records"].as_array().unwrap().iter()
                    .map(|r| (r["epoch"].as_u64().unwrap(), record(r))).collect();
                for (_, r) in &recs { t.insert_epoch_record(r.clone()); }
                let mut outs = Vec::new();
                for s in v["steps"].as_array().unwrap() {
                    let votes: Vec<PqfVote> = s["votes"].as_array().unwrap().iter().map(mk_vote).collect();
                    outs.push(match t.submit_direct_proof(s["epoch"].as_u64().unwrap(), s["slot"].as_u64().unwrap(), block_bytes(s["block"].as_u64().unwrap()), &votes) {
                        Ok(o) => json!({
                            "ok": true,
                            "withheld": o.withheld_due_to_gap,
                            "highest_contiguous": t.highest_contiguous_epoch(),
                            "highest_reportable": o.highest_reportable.map(|c| json!({"epoch": c.epoch, "slot": c.slot, "block": c.block_id[0]})),
                        }),
                        Err(e) => json!({"error": verify_err(&e)}),
                    });
                }
                (Value::Array(outs), v["lean"].clone(), "")
            }
            _ => (Value::Null, Value::Null, "unknown kind"),
        };
        let _ = ML_DSA_44_SIG_LEN;
        total += 1;
        let ok = rust == lean;
        if ok { matched += 1; } else { diverged += 1; }
        println!("{} {} {}{}", if ok { "MATCH" } else { "DIFF " }, kind, id, if note.is_empty() { String::new() } else { format!(" ({note})") });
        if !ok {
            println!("   lean: {}", lean);
            println!("   rust: {}", rust);
        }
        rows.push(json!({"id": id, "kind": kind, "match": ok, "lean": lean, "rust": rust}));
    }
    println!("total {total}, match {matched}, diverged {diverged}");
    std::fs::write("diff-results.json", serde_json::to_string_pretty(&json!({"total": total, "match": matched, "diverged": diverged, "rows": rows})).unwrap()).unwrap();
}
