/-
  Simd0772Lean.Vectors

  Deterministic conformance vectors. Each vector records the input and the
  verdict computed by the Lean model. The Rust harness in `crosscheck/`
  recomputes the verdict with `0xNyk/simd-0772-verifier` v0.2.0 and compares.
-/
import Simd0772Lean.Registration
import Simd0772Lean.Wire
import Simd0772Lean.Admission
import Simd0772Lean.Reassembly
import Simd0772Lean.Quorum
import Simd0772Lean.Tracker
import Simd0772Lean.Safety

namespace Simd0772Lean
namespace Vectors

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexByte (b : UInt8) : String :=
  String.ofList [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

def hex (bs : Bytes) : String := String.join (bs.map hexByte)

def repeatByte (b : UInt8) (n : Nat) : Bytes := List.replicate n b

def jsonStr (s : String) : String := "\"" ++ s ++ "\""

def jsonBool (b : Bool) : String := if b then "true" else "false"

structure Vec where
  id : String
  kind : String
  body : String

def regErrName : RegError → String
  | .instructionTooShort _ _ => "InstructionTooShort"
  | .invalidDiscriminant _ _ => "InvalidInstructionDiscriminant"
  | .invalidPdaLength _ _ => "InvalidPdaLength"
  | .invalidPdaDiscriminant _ => "InvalidPdaDiscriminant"

def wireErrName : WireError → String
  | .headerTooShort _ _ => "HeaderTooShort"
  | .unsupportedVersion _ => "UnsupportedVersion"
  | .invalidChunkIndex _ => "InvalidChunkIndex"
  | .invalidDatagramLength _ _ _ => "InvalidDatagramLength"
  | .shredVersionMismatch _ _ => "ShredVersionMismatch"

def reasmErrName : ReasmError → String
  | .wire e => wireErrName e
  | .unknownPeer _ => "UnknownPeer"
  | .conflictingChunk _ => "ConflictingChunk"
  | .bufferFull _ => "BufferFull"

def proofErrName : ProofError → String
  | .nextEpochNotAdjacent _ _ => "MissingEpochRecord"
  | .slotOutsideEpoch _ _ => "SlotOutsideEpoch"
  | .zeroTotalStake _ => "ZeroTotalStake"
  | .inconsistentVoteTarget => "InconsistentVoteTarget"
  | .insufficientCurrent _ _ => "InsufficientCurrentEpochStake"
  | .insufficientNext _ _ => "InsufficientNextEpochStake"

def verdictJson : Except String String → String
  | .ok s => "{\"ok\":true,\"value\":" ++ s ++ "}"
  | .error e => "{\"ok\":false,\"error\":" ++ jsonStr e ++ "}"

def regVerdict (r : Except RegError Bytes) : String :=
  match r with
  | .ok b => verdictJson (.ok (jsonStr (hex b)))
  | .error e => verdictJson (.error (regErrName e))

def regUnitVerdict (r : Except RegError Unit) : String :=
  match r with
  | .ok _ => verdictJson (.ok "null")
  | .error e => verdictJson (.error (regErrName e))

/-! ## Registration vectors -/

def pkA : Bytes := repeatByte 7 1312
def popA : Bytes := repeatByte 9 2420

def registerVectors : List Vec :=
  let good := encodeRegister ⟨pkA, popA⟩
  let mk (id : String) (data : Bytes) : Vec :=
    ⟨id, "register_ix",
      "\"data\":" ++ jsonStr (hex data) ++ ",\"lean\":" ++
        regVerdict ((decodeRegister data).map fun ix => ix.publicKey ++ ix.proofOfPossession)⟩
  [ mk "register_ok" good
  , mk "register_trailing_ignored" (good ++ [1, 2, 3])
  , mk "register_short_3735" (good.take 3735)
  , mk "register_empty" []
  , mk "register_wrong_discriminant" (encU32LE 20 ++ pkA ++ popA)
  , mk "register_disc_22" (encU32LE 22 ++ pkA ++ popA)
  ]

def unregisterVectors : List Vec :=
  let mk (id : String) (data : Bytes) : Vec :=
    ⟨id, "unregister_ix",
      "\"data\":" ++ jsonStr (hex data) ++ ",\"lean\":" ++ regUnitVerdict (decodeUnregister data)⟩
  [ mk "unregister_ok" encodeUnregister
  , mk "unregister_trailing_ignored" (encodeUnregister ++ [0xff])
  , mk "unregister_short" [0x16, 0, 0]
  , mk "unregister_wrong_discriminant" (encU32LE 21)
  ]

def pdaVectors : List Vec :=
  let good := encodePda pkA
  let mk (id : String) (data : Bytes) : Vec :=
    ⟨id, "pda",
      "\"data\":" ++ jsonStr (hex data) ++ ",\"lean\":" ++ regVerdict (decodePda data)⟩
  [ mk "pda_ok" good
  , mk "pda_len_1315" (good.take 1315)
  , mk "pda_len_1317" (good ++ [0])
  , mk "pda_bad_discriminant" ([0x51, 0x51, 0x46, 0x31] ++ pkA)
  , mk "pda_empty" []
  ]

/-! ## Chunk vectors -/

def blockA : Bytes := repeatByte 3 32

def mkChunk (idx : Nat) (payloadLen : Nat) (version : Nat) (shred : Nat) : Bytes :=
  encodeChunk ⟨version, idx, shred, 1050, blockA, repeatByte (UInt8.ofNat (idx + 1)) payloadLen⟩

def chunkVerdict (r : Except WireError VoteChunk) : String :=
  match r with
  | .ok c => verdictJson (.ok ("{\"chunk_index\":" ++ toString c.chunkIndex ++
      ",\"slot\":" ++ toString c.slot ++ ",\"payload\":" ++ jsonStr (hex c.payload) ++ "}"))
  | .error e => verdictJson (.error (wireErrName e))

def chunkVectors : List Vec :=
  let sv := 50093
  let mk (id : String) (d : Bytes) : Vec :=
    ⟨id, "chunk",
      "\"datagram\":" ++ jsonStr (hex d) ++ ",\"expected_shred_version\":" ++ toString sv ++
      ",\"lean\":" ++ chunkVerdict (decodeChunk d sv)⟩
  [ mk "chunk0_ok" (mkChunk 0 1080 2 sv)
  , mk "chunk1_ok" (mkChunk 1 1080 2 sv)
  , mk "chunk2_ok" (mkChunk 2 260 2 sv)
  , mk "chunk0_short_1123" ((mkChunk 0 1080 2 sv).take 1123)
  , mk "chunk0_long_1125" (mkChunk 0 1080 2 sv ++ [0])
  , mk "chunk2_long_305" (mkChunk 2 260 2 sv ++ [0])
  , mk "chunk_header_short" (List.replicate 43 0)
  , mk "chunk_version_1" (mkChunk 0 1080 1 sv)
  , mk "chunk_version_3" (mkChunk 1 1080 3 sv)
  , mk "chunk_index_3" (UInt8.ofNat 2 :: 3 :: (encU16LE sv ++ encU64LE 1050 ++ blockA ++ repeatByte 1 260))
  , mk "chunk_shred_mismatch" (mkChunk 0 1080 2 (sv + 1))
  ]

/-! ## Reassembly vectors -/

def peerOf (acct : Nat) : Peer := repeatByte (UInt8.ofNat (255 - acct)) 32
def acctOf (acct : Nat) : Account := repeatByte (UInt8.ofNat acct) 32

def testMaps : List RankMap :=
  [ ⟨1000, 1100, [(peerOf 1, acctOf 1), (peerOf 2, acctOf 2)]⟩
  , ⟨1100, 1200, [(peerOf 1, acctOf 1)]⟩ ]

def sigBytes : Bytes :=
  repeatByte 0xa0 1080 ++ repeatByte 0xb0 1080 ++ repeatByte 0xc0 260

def chunkOfSig (idx : Nat) (slot : Nat) (bid : Bytes) (sig : Bytes) : Bytes :=
  let payload := match idx with
    | 0 => sig.take 1080
    | 1 => (sig.drop 1080).take 1080
    | _ => (sig.drop 2160).take 260
  encodeChunk ⟨2, idx, 50093, slot, bid, payload⟩

structure RStep where
  peer : Nat
  datagram : Bytes

def outcomeJson : Except ReasmError (Option Vote) → String
  | .error e => "{\"status\":\"error\",\"error\":" ++ jsonStr (reasmErrName e) ++ "}"
  | .ok none => "{\"status\":\"pending\"}"
  | .ok (some v) =>
    "{\"status\":\"complete\",\"slot\":" ++ toString v.slot ++
    ",\"vote_account\":" ++ jsonStr (hex v.voteAccount) ++
    ",\"signature\":" ++ jsonStr (hex v.signature) ++ "}"

def runReasm (maxPer : Nat) (steps : List RStep) : List String :=
  let rec go (st : ReasmState) : List RStep → List String
    | [] => []
    | s :: rest =>
      match ingest testMaps 50093 maxPer st (peerOf s.peer) s.datagram with
      | .pending st' => "{\"status\":\"pending\"}" :: go st' rest
      | .done st' v => outcomeJson (.ok (some v)) :: go st' rest
      | .failed st' e => outcomeJson (.error e) :: go st' rest
  go emptyState steps

def reasmVector (id : String) (maxPer : Nat) (steps : List RStep) : Vec :=
  let stepsJson := String.intercalate "," (steps.map fun s =>
    "{\"peer\":" ++ toString s.peer ++ ",\"datagram\":" ++ jsonStr (hex s.datagram) ++ "}")
  let outs := runReasm maxPer steps
  ⟨id, "reassembly_sequence",
    "\"max_per_voter\":" ++ toString maxPer ++
    ",\"maps\":[{\"start\":1000,\"stop\":1100,\"peers\":[1,2]},{\"start\":1100,\"stop\":1200,\"peers\":[1]}]" ++
    ",\"steps\":[" ++ stepsJson ++ "],\"lean\":[" ++ String.intercalate "," outs ++ "]"⟩

def bid1050 : Bytes := blockA
def bid1051 : Bytes := repeatByte 4 32
def bid1052 : Bytes := repeatByte 5 32

def reassemblyVectors : List Vec :=
  let c (i slot : Nat) (bid : Bytes) := chunkOfSig i slot bid sigBytes
  let conflict := chunkOfSig 0 1050 bid1050 (repeatByte 0xa1 1080 ++ repeatByte 0xb0 1080 ++ repeatByte 0xc0 260)
  [ reasmVector "reasm_in_order" 16 [⟨1, c 0 1050 bid1050⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 2 1050 bid1050⟩]
  , reasmVector "reasm_reverse_order" 16 [⟨1, c 2 1050 bid1050⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 0 1050 bid1050⟩]
  , reasmVector "reasm_identical_duplicate" 16
      [⟨1, c 0 1050 bid1050⟩, ⟨1, c 0 1050 bid1050⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 2 1050 bid1050⟩]
  , reasmVector "reasm_conflicting_duplicate" 16
      [⟨1, c 0 1050 bid1050⟩, ⟨1, conflict⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 2 1050 bid1050⟩]
  , reasmVector "reasm_unknown_peer" 16 [⟨9, c 0 1050 bid1050⟩]
  , reasmVector "reasm_two_vote_accounts_not_mixed" 16
      [⟨1, c 0 1050 bid1050⟩, ⟨2, c 1 1050 bid1050⟩, ⟨2, c 2 1050 bid1050⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 2 1050 bid1050⟩]
  , reasmVector "reasm_slot_epoch_map_next_epoch_peer_absent" 16
      [⟨2, c 0 1150 bid1050⟩]
  , reasmVector "reasm_late_chunk_uses_slot_epoch" 16
      [⟨1, c 0 1050 bid1050⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 2 1050 bid1050⟩]
  , reasmVector "reasm_bound_evicts_older_slot" 1
      [⟨1, c 0 1050 bid1050⟩, ⟨1, c 0 1051 bid1051⟩, ⟨1, c 1 1050 bid1050⟩, ⟨1, c 1 1051 bid1051⟩, ⟨1, c 2 1051 bid1051⟩]
  , reasmVector "reasm_bound_refuses_older_or_equal" 1
      [⟨1, c 0 1051 bid1051⟩, ⟨1, c 0 1050 bid1050⟩]
  , reasmVector "reasm_chunk_index_3" 16
      [⟨1, UInt8.ofNat 2 :: 3 :: (encU16LE 50093 ++ encU64LE 1050 ++ bid1050 ++ repeatByte 1 260)⟩]
  ]

/-! ## Admission vectors -/

def cand (acct key : Nat) (stake : Nat) : Candidate := ⟨acctOf acct, repeatByte (UInt8.ofNat key) 1312, stake⟩

def admissionVector (id : String) (cs : List Candidate) : Vec :=
  let input := String.intercalate "," (cs.map fun c =>
    "{\"account\":" ++ toString (c.account.head?.getD 0).toNat ++
    ",\"key\":" ++ toString (c.key.head?.getD 0).toNat ++
    ",\"stake\":" ++ toString c.stake ++ "}")
  let out := excludeSharedKeys cs
  let outJson := String.intercalate "," (out.map fun c => toString (c.account.head?.getD 0).toNat)
  ⟨id, "admission", "\"eligible\":[" ++ input ++ "],\"lean\":[" ++ outJson ++ "]"⟩

def admissionVectors : List Vec :=
  [ admissionVector "admission_all_unique" [cand 1 1 10, cand 2 2 20, cand 3 3 30]
  , admissionVector "admission_shared_key_excludes_both" [cand 1 7 100, cand 2 7 1, cand 3 3 50]
  , admissionVector "admission_three_share_key" [cand 1 7 1, cand 2 7 1, cand 3 7 1, cand 4 4 1]
  , admissionVector "admission_shared_after_filter_only" [cand 1 7 1, cand 2 8 1]
  ]

/-! ## Direct proof vectors -/

structure PVote where
  account : Nat
  keySeed : Nat
  valid : Bool
  slot : Nat
  block : Nat

structure PRecord where
  epoch : Nat
  start : Nat
  stop : Nat
  entries : List (Nat × Nat × Nat) -- account, stake, key seed

def toRecord (r : PRecord) : Record := r.entries.map fun e => ⟨e.1, e.2.1⟩

def proofVector (id : String) (e e1 : PRecord) (slot block : Nat) (votes : List PVote) : Vec :=
  let recJson := fun (r : PRecord) =>
    "{\"epoch\":" ++ toString r.epoch ++ ",\"start\":" ++ toString r.start ++
    ",\"stop\":" ++ toString r.stop ++ ",\"entries\":[" ++
    String.intercalate "," (r.entries.map fun x =>
      "{\"account\":" ++ toString x.1 ++ ",\"stake\":" ++ toString x.2.1 ++
      ",\"key\":" ++ toString x.2.2 ++ "}") ++ "]}"
  let votesJson := String.intercalate "," (votes.map fun v =>
    "{\"account\":" ++ toString v.account ++ ",\"key\":" ++ toString v.keySeed ++
    ",\"valid\":" ++ jsonBool v.valid ++ ",\"slot\":" ++ toString v.slot ++
    ",\"block\":" ++ toString v.block ++ "}")
  let vin : List VoteIn := votes.map fun v =>
    let keyE := (e.entries.find? fun x => x.1 = v.account).map (·.2.2)
    let valid := v.valid && keyE = some v.keySeed
    ⟨v.account, v.slot, v.block, valid⟩
  let infoE : EpochInfo := ⟨e.epoch, e.start, e.stop, toRecord e⟩
  let infoE1 : EpochInfo := ⟨e1.epoch, e1.start, e1.stop, toRecord e1⟩
  let guarded := verifyDirectProof true true infoE infoE1 slot block vin
  let spec := verifyDirectProof false false infoE infoE1 slot block vin
  let showV := fun (r : Except ProofError (List Nat)) =>
    match r with
    | .ok S => "{\"ok\":true,\"signers\":[" ++ String.intercalate "," (S.map toString) ++ "]}"
    | .error err => "{\"ok\":false,\"error\":" ++ jsonStr (proofErrName err) ++ "}"
  ⟨id, "direct_proof",
    "\"epoch\":" ++ recJson e ++ ",\"next\":" ++ recJson e1 ++
    ",\"slot\":" ++ toString slot ++ ",\"block\":" ++ toString block ++
    ",\"votes\":[" ++ votesJson ++ "]" ++
    ",\"lean_guarded\":" ++ showV guarded ++
    ",\"lean_spec\":" ++ showV spec⟩

def rec100 (epoch : Nat) (entries : List (Nat × Nat × Nat)) : PRecord :=
  ⟨epoch, epoch * 100, (epoch + 1) * 100, entries⟩

def three : List (Nat × Nat × Nat) := [(1, 35, 10), (2, 30, 20), (3, 35, 30)]

def proofVectors : List Vec :=
  [ proofVector "proof_happy_65" (rec100 10 three) (rec100 11 three) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]
  , proofVector "proof_60_and_59_fails" (rec100 10 [(1, 60, 1), (2, 40, 2)])
      (rec100 11 [(1, 59, 1), (2, 41, 2)]) 1050 1 [⟨1, 1, true, 1050, 1⟩]
  , proofVector "proof_exactly_60_passes" (rec100 10 [(1, 60, 1), (2, 40, 2)])
      (rec100 11 [(1, 60, 1), (2, 40, 2)]) 1050 1 [⟨1, 1, true, 1050, 1⟩]
  , proofVector "proof_duplicate_vote_not_double_counted" (rec100 10 three) (rec100 11 three) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]
  , proofVector "proof_signer_only_in_E_not_counted" (rec100 10 three)
      (rec100 11 [(1, 35, 10), (3, 65, 30)]) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]
  , proofVector "proof_zero_total_stake" (rec100 10 []) (rec100 11 []) 1050 1 []
  , proofVector "proof_slot_outside_epoch" (rec100 10 three) (rec100 11 three) 1150 1
      [⟨1, 10, true, 1150, 1⟩, ⟨2, 20, true, 1150, 1⟩]
  , proofVector "proof_next_epoch_not_adjacent" (rec100 10 three) (rec100 12 three) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]
  , proofVector "proof_inconsistent_target" (rec100 10 three) (rec100 11 three) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 2⟩]
  , proofVector "proof_invalid_signature_not_counted" (rec100 10 three) (rec100 11 three) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, false, 1050, 1⟩]
  , proofVector "proof_late_rotation_uses_E_key" (rec100 11 three) (rec100 12 [(1, 35, 10), (2, 30, 21), (3, 35, 30)])
      1199 1 [⟨1, 10, true, 1199, 1⟩, ⟨2, 21, true, 1199, 1⟩]
  , proofVector "proof_current_59_next_60_fails" (rec100 10 [(1, 59, 1), (2, 41, 2)])
      (rec100 11 [(1, 60, 1), (2, 40, 2)]) 1050 1 [⟨1, 1, true, 1050, 1⟩]
  , proofVector "proof_large_u64_stakes" (rec100 10 [(1, 9223372036854775808, 1), (2, 9223372036854775808, 2)])
      (rec100 11 [(1, 9223372036854775808, 1), (2, 9223372036854775808, 2)]) 1050 1
      [⟨1, 1, true, 1050, 1⟩, ⟨2, 2, true, 1050, 1⟩]
  , proofVector "proof_duplicate_signer_three_copies" (rec100 10 three) (rec100 11 three) 1050 1
      [⟨1, 10, true, 1050, 1⟩, ⟨1, 10, true, 1050, 1⟩, ⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]
  , proofVector "proof_late_rotation_historical_key" (rec100 11 three)
      (rec100 12 [(1, 35, 10), (2, 30, 21), (3, 35, 30)])
      1199 1 [⟨1, 10, true, 1199, 1⟩, ⟨2, 20, true, 1199, 1⟩]
  ]

/-! ## Tracker vectors -/

structure TStep where
  epoch : Nat
  slot : Nat
  block : Nat
  votes : List PVote

def trackerVector (id : String) (activation : Nat) (records : List PRecord) (steps : List TStep) : Vec :=
  let recs := String.intercalate "," (records.map fun r =>
    "{\"epoch\":" ++ toString r.epoch ++ ",\"start\":" ++ toString r.start ++
    ",\"stop\":" ++ toString r.stop ++ ",\"entries\":[" ++
    String.intercalate "," (r.entries.map fun x =>
      "{\"account\":" ++ toString x.1 ++ ",\"stake\":" ++ toString x.2.1 ++
      ",\"key\":" ++ toString x.2.2 ++ "}") ++ "]}")
  let stepsJson := String.intercalate "," (steps.map fun s =>
    "{\"epoch\":" ++ toString s.epoch ++ ",\"slot\":" ++ toString s.slot ++
    ",\"block\":" ++ toString s.block ++ ",\"votes\":[" ++
    String.intercalate "," (s.votes.map fun v =>
      "{\"account\":" ++ toString v.account ++ ",\"key\":" ++ toString v.keySeed ++
      ",\"valid\":" ++ jsonBool v.valid ++ ",\"slot\":" ++ toString v.slot ++
      ",\"block\":" ++ toString v.block ++ "}") ++ "]}")
  -- Lean tracker simulation
  let rec go (t : Tracker) : List TStep → List String
    | [] => []
    | s :: rest =>
      let e := records.find? fun r => r.epoch = s.epoch
      let e1 := records.find? fun r => r.epoch = s.epoch + 1
      let out :=
        if s.epoch < activation then "{\"error\":\"EpochBeforeActivation\"}"
        else match e, e1 with
        | some e, some e1 =>
          let vin : List VoteIn := s.votes.map fun v =>
            let keyE := (e.entries.find? fun x => x.1 = v.account).map (·.2.2)
            ⟨v.account, v.slot, v.block, v.valid && keyE = some v.keySeed⟩
          match verifyDirectProof true true ⟨e.epoch, e.start, e.stop, toRecord e⟩
              ⟨e1.epoch, e1.start, e1.stop, toRecord e1⟩ s.slot s.block vin with
          | .error err => "{\"error\":" ++ jsonStr (proofErrName err) ++ "}"
          | .ok _ =>
            let conflict := t.verified.any fun c => c.slot = s.slot && c.block ≠ s.block
            if conflict then "{\"error\":\"ConflictingSlotProof\"}"
            else
              let t' := { t with verified := t.verified ++ [⟨s.epoch, s.slot, s.block⟩] }
              let rep := match reportable t' with
                | none => "null"
                | some c => "{\"epoch\":" ++ toString c.epoch ++ ",\"slot\":" ++ toString c.slot ++
                    ",\"block\":" ++ toString c.block ++ "}"
              let cont := match highestContiguous t' with
                | none => "null"
                | some h => toString h
              let wh := withheld t' ⟨s.epoch, s.slot, s.block⟩
              -- continue with t' by threading state: handled below
              "{\"ok\":true,\"withheld\":" ++ jsonBool wh ++ ",\"highest_contiguous\":" ++ cont ++
                ",\"highest_reportable\":" ++ rep ++ "}"
        | _, _ => "{\"error\":\"MissingEpochRecord\"}"
      let t' :=
        if out.startsWith "{\"ok\"" then { t with verified := t.verified ++ [⟨s.epoch, s.slot, s.block⟩] } else t
      out :: go t' rest
  let outs := go (Tracker.empty activation) steps
  ⟨id, "tracker_sequence",
    "\"activation\":" ++ toString activation ++ ",\"records\":[" ++ recs ++
    "],\"steps\":[" ++ stepsJson ++ "],\"lean\":[" ++ String.intercalate "," outs ++ "]"⟩

def rot12 : List (Nat × Nat × Nat) := [(1, 35, 10), (2, 30, 21), (3, 35, 30)]

def trackerVectors : List Vec :=
  [ trackerVector "tracker_qavvi_late_rotation" 10
      [rec100 10 three, rec100 11 three, rec100 12 rot12, rec100 13 rot12]
      [ ⟨10, 1050, 1, [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]⟩
      , ⟨12, 1204, 2, [⟨1, 10, true, 1204, 2⟩, ⟨2, 21, true, 1204, 2⟩]⟩
      , ⟨11, 1199, 3, [⟨1, 10, true, 1199, 3⟩, ⟨2, 21, true, 1199, 3⟩]⟩
      , ⟨11, 1199, 3, [⟨1, 10, true, 1199, 3⟩, ⟨2, 20, true, 1199, 3⟩]⟩ ]
  , trackerVector "tracker_gap_reverse_fill" 10
      [rec100 10 three, rec100 11 three, rec100 12 three, rec100 13 three, rec100 14 three]
      [ ⟨10, 1050, 1, [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]⟩
      , ⟨13, 1350, 4, [⟨1, 10, true, 1350, 4⟩, ⟨2, 20, true, 1350, 4⟩]⟩
      , ⟨12, 1250, 3, [⟨1, 10, true, 1250, 3⟩, ⟨2, 20, true, 1250, 3⟩]⟩
      , ⟨11, 1150, 2, [⟨1, 10, true, 1150, 2⟩, ⟨2, 20, true, 1150, 2⟩]⟩ ]
  , trackerVector "tracker_before_activation" 10 [rec100 9 three, rec100 10 three]
      [⟨9, 950, 1, [⟨1, 10, true, 950, 1⟩, ⟨2, 20, true, 950, 1⟩]⟩]
  , trackerVector "tracker_slot_outside_epoch" 10 [rec100 10 three, rec100 11 three]
      [⟨10, 1150, 1, [⟨1, 10, true, 1150, 1⟩, ⟨2, 20, true, 1150, 1⟩]⟩]
  , trackerVector "tracker_conflicting_slot_proof" 10 [rec100 10 three, rec100 11 three]
      [ ⟨10, 1050, 1, [⟨1, 10, true, 1050, 1⟩, ⟨2, 20, true, 1050, 1⟩]⟩
      , ⟨10, 1050, 2, [⟨1, 10, true, 1050, 2⟩, ⟨2, 20, true, 1050, 2⟩, ⟨3, 30, true, 1050, 2⟩]⟩ ]
  ]

def allVectors : List Vec :=
  registerVectors ++ unregisterVectors ++ pdaVectors ++ chunkVectors ++
  reassemblyVectors ++ admissionVectors ++ proofVectors ++ trackerVectors

def render (vs : List Vec) : String :=
  "{\n  \"spec_commit\": \"22a89cbdb526db9f08ec05e5cc3f813ade5e5568\",\n" ++
  "  \"verifier_commit\": \"ec45f9b6b1d9b7ea670bc88217e86e234e1f1847\",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" (vs.map fun v =>
    "    {\"id\": " ++ jsonStr v.id ++ ", \"kind\": " ++ jsonStr v.kind ++ ", " ++ v.body ++ "}") ++
  "\n  ]\n}\n"

def run (args : List String) : IO UInt32 := do
  let out := args.head?.getD "vectors/conformance.json"
  IO.FS.writeFile out (render allVectors)
  IO.println s!"wrote {out}: {allVectors.length} vectors"
  return 0

end Vectors
end Simd0772Lean
