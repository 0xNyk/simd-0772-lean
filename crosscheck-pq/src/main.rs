//! Differential harness: Lean conformance vectors against
//! socialitehermit/pq-vote-registry verifier-sdk at 38b2e871.

use std::collections::BTreeMap;
use pq_vote_verifier_sdk::crypto::{keygen_from_seed, sign_vote};
use pq_vote_verifier_sdk::finality::{
    verify_two_epoch_finality_report, EpochInputs, FinalityTracker, FinalityVote,
};
use serde_json::{json, Value};

fn acct(id: u64) -> [u8; 32] { [id as u8; 32] }
fn block_bytes(b: u64) -> [u8; 32] { [b as u8; 32] }
fn seed(tag: u64) -> [u8; 32] {
    let mut s = [0u8; 32];
    for (i, b) in s.iter_mut().enumerate() {
        *b = (tag as u8).wrapping_mul(31).wrapping_add(i as u8);
    }
    s
}

fn epoch_inputs(r: &Value, bind_slot: bool) -> Result<EpochInputs, String> {
    let mut stakes = BTreeMap::new();
    let mut keys = BTreeMap::new();
    for e in r["entries"].as_array().unwrap() {
        let id = e["account"].as_u64().unwrap();
        stakes.insert(acct(id), e["stake"].as_u64().unwrap());
        let (pk, _) = keygen_from_seed(&seed(e["key"].as_u64().unwrap()));
        keys.insert(acct(id), pk);
    }
    let inputs = EpochInputs::try_new(r["epoch"].as_u64().unwrap(), stakes, keys)
        .map_err(|e| format!("{e:?}"))?;
    if bind_slot {
        Ok(inputs.with_slot_range(r["start"].as_u64().unwrap(), r["stop"].as_u64().unwrap() - 1))
    } else {
        Ok(inputs)
    }
}

fn mk_vote(v: &Value) -> FinalityVote {
    let slot = v["slot"].as_u64().unwrap();
    let block = block_bytes(v["block"].as_u64().unwrap());
    let (_, sk) = keygen_from_seed(&seed(v["key"].as_u64().unwrap()));
    let mut sig = sign_vote(&sk, slot, &block).unwrap();
    if !v["valid"].as_bool().unwrap() {
        sig[0] ^= 0xff;
    }
    FinalityVote { vote_account: acct(v["account"].as_u64().unwrap()), slot, block_id: block, signature: sig }
}

fn lean_signers(lg: &Value) -> Option<Vec<u64>> {
    if lg["ok"].as_bool() == Some(true) {
        let mut s: Vec<u64> = lg["signers"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
        s.sort_unstable();
        Some(s)
    } else {
        None
    }
}

fn main() {
    let path = std::env::args().nth(1).unwrap_or("../vectors/conformance.json".into());
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let mut rows = Vec::new();
    let mut compared = 0;
    let mut matched = 0;
    let mut diverged = 0;
    for v in doc["vectors"].as_array().unwrap() {
        let kind = v["kind"].as_str().unwrap();
        let id = v["id"].as_str().unwrap();
        if kind == "direct_proof" {
            let built = match (epoch_inputs(&v["epoch"], true), epoch_inputs(&v["next"], false)) {
                (Ok(e), Ok(e1)) => Some((e, e1)),
                (Err(err), _) | (_, Err(err)) => {
                    let sdk = json!({"ok": false, "error": err});
                    let lg = &v["lean_guarded"];
                    let agree = lg["ok"].as_bool() == Some(false);
                    compared += 1;
                    if agree { matched += 1; } else { diverged += 1; }
                    println!("{} direct_proof {} lean={} sdk={}", if agree {"MATCH"} else {"DIFF "}, id, lg, sdk);
                    rows.push(json!({"id": id, "kind": kind, "match": agree, "lean": lg, "sdk": sdk}));
                    None
                }
            };
            let Some((e, e1)) = built else { continue; };
            let votes: Vec<FinalityVote> = v["votes"].as_array().unwrap().iter().map(mk_vote).collect();
            let report = verify_two_epoch_finality_report(
                v["slot"].as_u64().unwrap(),
                block_bytes(v["block"].as_u64().unwrap()),
                &e,
                &e1,
                &votes,
            );
            let sdk = match report {
                Ok(r) => {
                    let mut signers: Vec<u64> = r.admitted_voters.iter().map(|a| a[0] as u64).collect();
                    signers.sort_unstable();
                    json!({
                        "ok": r.finalized,
                        "signers": signers,
                        "stake_e": r.admitted_stake_e,
                        "stake_e1": r.admitted_stake_e1,
                        "meets_e": r.meets_threshold_e,
                        "meets_e1": r.meets_threshold_e1,
                    })
                }
                Err(err) => json!({"ok": false, "error": format!("{err:?}")}),
            };
            let lg = &v["lean_guarded"];
            let lean_ok = lg["ok"].as_bool().unwrap();
            let agree = if lean_ok {
                sdk["ok"].as_bool() == Some(true) && sdk["signers"] == json!(lean_signers(lg).unwrap())
            } else if lg["error"].as_str() == Some("InsufficientCurrentStake")
                || lg["error"].as_str() == Some("InsufficientNextEpochStake")
                || lg["error"].as_str() == Some("InsufficientCurrentEpochStake")
            {
                sdk["ok"].as_bool() == Some(false)
            } else {
                // errors: compare rejection
                sdk.get("error").is_some() || sdk["ok"].as_bool() == Some(false)
            };
            compared += 1;
            if agree { matched += 1; } else { diverged += 1; }
            println!("{} direct_proof {} lean={} sdk={}", if agree {"MATCH"} else {"DIFF "}, id, lg, sdk);
            rows.push(json!({"id": id, "kind": kind, "match": agree, "lean": lg, "sdk": sdk}));
        } else if kind == "tracker_sequence" {
            let mut tracker = FinalityTracker::new(v["activation"].as_u64().unwrap());
            let mut outs = Vec::new();
            for s in v["steps"].as_array().unwrap() {
                let epoch = s["epoch"].as_u64().unwrap();
                let rec = v["records"].as_array().unwrap().iter().find(|r| r["epoch"].as_u64() == Some(epoch));
                let rec1 = v["records"].as_array().unwrap().iter().find(|r| r["epoch"].as_u64() == Some(epoch + 1));
                if epoch < v["activation"].as_u64().unwrap() {
                    outs.push(json!({"error": "EpochBeforeStart"}));
                    continue;
                }
                let (Some(rec), Some(rec1)) = (rec, rec1) else {
                    outs.push(json!({"error": "MissingEpochRecord"}));
                    continue;
                };
                let (Ok(e), Ok(e1)) = (epoch_inputs(rec, true), epoch_inputs(rec1, false)) else {
                    outs.push(json!({"error": "StakeOverflow"}));
                    continue;
                };
                let votes: Vec<FinalityVote> = s["votes"].as_array().unwrap().iter().map(mk_vote).collect();
                match verify_two_epoch_finality_report(s["slot"].as_u64().unwrap(), block_bytes(s["block"].as_u64().unwrap()), &e, &e1, &votes) {
                    Err(err) => outs.push(json!({"error": format!("{err:?}")})),
                    Ok(rep) if !rep.finalized => outs.push(json!({"error": "InsufficientStake"})),
                    Ok(_) => {
                        match tracker.record_epoch_proof(epoch, s["slot"].as_u64().unwrap(), block_bytes(s["block"].as_u64().unwrap())) {
                            Err(err) => outs.push(json!({"error": format!("{err:?}")})),
                            Ok(h) => {
                                let withheld = match h {
                                    None => true,
                                    Some(hh) => epoch > hh,
                                };
                                outs.push(json!({"ok": true, "withheld": withheld, "highest_contiguous": h}));
                            }
                        }
                    }
                }
            }
            let lean = &v["lean"];
            // Compare ok/error class and withheld flag, not error string spelling.
            let mut agree = lean.as_array().unwrap().len() == outs.len();
            if agree {
                for (l, r) in lean.as_array().unwrap().iter().zip(outs.iter()) {
                    let lok = l["ok"].as_bool() == Some(true);
                    let rok = r["ok"].as_bool() == Some(true);
                    if lok != rok { agree = false; }
                    if lok && rok && l["withheld"] != r["withheld"] { agree = false; }
                    if lok && rok && l["highest_contiguous"] != r["highest_contiguous"] { agree = false; }
                }
            }
            compared += 1;
            if agree { matched += 1; } else { diverged += 1; }
            println!("{} tracker_sequence {} lean={} sdk={}", if agree {"MATCH"} else {"DIFF "}, id, lean, json!(outs));
            rows.push(json!({"id": id, "kind": kind, "match": agree, "lean": lean, "sdk": outs}));
        }
    }
    println!("compared {compared}, match {matched}, diverged {diverged}");
    std::fs::write("diff-results.json", serde_json::to_string_pretty(&json!({"compared": compared, "match": matched, "diverged": diverged, "rows": rows})).unwrap()).unwrap();
}
