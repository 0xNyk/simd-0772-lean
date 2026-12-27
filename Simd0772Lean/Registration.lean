/-
  Simd0772Lean.Registration

  `VoteInstruction::RegisterMlDsa44Pubkey` (discriminant 21) and
  `VoteInstruction::UnregisterMlDsa44Pubkey` (discriminant 22) instruction
  data, the `PQF1` registration PDA layout, the proof-of-possession message,
  and the registration cadence.

  Spec pin: merge commit 22a89cbdb526db9f08ec05e5cc3f813ade5e5568.
  Lines 95-110 (instruction layout), 112-126 (PoP message), 146-153 (PDA
  layout), 191-193 (cadence), 249-251 (removal cadence wording).

  Not modelled: account ownership, signer and withdrawer checks, feature
  gates, rent, compute units, PDA address derivation, and the ML-DSA-44
  verification of the proof itself (the proof enters as opaque bytes).
-/
import Simd0772Lean.Bytes

namespace Simd0772Lean

/-! ## Constants -/

/-- Line 101: registration discriminant `21u32`. -/
def registerDiscriminant : Nat := 21
/-- Unregistration discriminant `22u32`. -/
def unregisterDiscriminant : Nat := 22
/-- Line 105: encoded registration instruction is 3,736 bytes. -/
def registerInstructionLen : Nat := 4 + mldsa44PkLen + mldsa44SigLen
/-- Line 125: PoP message is 32 + 1,312 = 1,344 bytes. -/
def popMessageLen : Nat := 32 + mldsa44PkLen
/-- Line 150: PDA discriminant `PQF1` = LE u32 `0x31465150`, bytes `50 51 46 31`. -/
def pdaDiscriminant : Bytes := [0x50, 0x51, 0x46, 0x31]
/-- PDA data is exactly 1,316 bytes. -/
def pdaLen : Nat := 4 + mldsa44PkLen
/-- Line 162: second PDA seed `b"pq_finalization_vote_pubkey"`. -/
def pdaSeedTag : Bytes :=
  [0x70, 0x71, 0x5f, 0x66, 0x69, 0x6e, 0x61, 0x6c, 0x69, 0x7a, 0x61, 0x74, 0x69, 0x6f,
   0x6e, 0x5f, 0x76, 0x6f, 0x74, 0x65, 0x5f, 0x70, 0x75, 0x62, 0x6b, 0x65, 0x79]
/-- Lines 117-118: PoP context `"ALPENGLOW_PQ_POP"` (16 ASCII bytes). -/
def popContext : Bytes :=
  [0x41, 0x4c, 0x50, 0x45, 0x4e, 0x47, 0x4c, 0x4f, 0x57, 0x5f, 0x50, 0x51, 0x5f, 0x50, 0x4f, 0x50]

theorem registerInstructionLen_eq : registerInstructionLen = 3736 := rfl
theorem popMessageLen_eq : popMessageLen = 1344 := rfl
theorem pdaLen_eq : pdaLen = 1316 := rfl
theorem pdaDiscriminant_is_le_u32 : pdaDiscriminant = encU32LE 0x31465150 := by decide
theorem pdaSeedTag_length : pdaSeedTag.length = 27 := rfl
theorem popContext_length : popContext.length = 16 := rfl

/-! ## Errors (mirroring `0xNyk/simd-0772-verifier` v0.2.0 classes) -/

inductive RegError where
  | instructionTooShort (actual minimum : Nat)
  | invalidDiscriminant (got expected : Nat)
  | invalidPdaLength (actual expected : Nat)
  | invalidPdaDiscriminant (got : Bytes)
  deriving Repr, DecidableEq

/-! ## Instruction decoding -/

/-- Shared prefix check: at least `minimum` bytes, then the LE u32 discriminant. -/
def checkInstruction (data : Bytes) (expected minimum : Nat) : Option RegError :=
  if data.length < minimum then some (.instructionTooShort data.length minimum)
  else
    match takeExact 4 data with
    | none => some (.instructionTooShort data.length minimum)
    | some (d, _) =>
      if leVal d = expected then none else some (.invalidDiscriminant (leVal d) expected)

structure RegisterIx where
  publicKey : Bytes
  proofOfPossession : Bytes
  deriving Repr, DecidableEq

/-- Decode `RegisterMlDsa44Pubkey`. Trailing bytes are ignored (line 110). -/
def decodeRegister (data : Bytes) : Except RegError RegisterIx :=
  match checkInstruction data registerDiscriminant registerInstructionLen with
  | some e => .error e
  | none =>
    .ok ⟨(data.drop 4).take mldsa44PkLen, ((data.drop 4).drop mldsa44PkLen).take mldsa44SigLen⟩

/-- Decode `UnregisterMlDsa44Pubkey`: discriminant `22u32`, no fields. -/
def decodeUnregister (data : Bytes) : Except RegError Unit :=
  match checkInstruction data unregisterDiscriminant 4 with
  | some e => .error e
  | none => .ok ()

def encodeRegister (ix : RegisterIx) : Bytes :=
  encU32LE registerDiscriminant ++ ix.publicKey ++ ix.proofOfPossession

def encodeUnregister : Bytes := encU32LE unregisterDiscriminant

theorem encodeRegister_length (ix : RegisterIx)
    (hk : ix.publicKey.length = mldsa44PkLen)
    (hp : ix.proofOfPossession.length = mldsa44SigLen) :
    (encodeRegister ix).length = 3736 := by
  simp [encodeRegister, encU32LE, encLE_length, hk, hp, mldsa44PkLen, mldsa44SigLen]

/-- A registration instruction shorter than 3,736 bytes is rejected (line 108). -/
theorem register_decode_short_rejected (data : Bytes) (h : data.length < 3736) :
    decodeRegister data = .error (.instructionTooShort data.length 3736) := by
  have h' : data.length < registerInstructionLen := h
  have hlt : data.length < registerInstructionLen := h
  simp [decodeRegister, checkInstruction, hlt]
  rfl

/-- Unregistration data shorter than 4 bytes is rejected. -/
theorem unregister_decode_short_rejected (data : Bytes) (h : data.length < 4) :
    decodeUnregister data = .error (.instructionTooShort data.length 4) := by
  simp [decodeUnregister, checkInstruction, h]

theorem drop4_append (d rest : Bytes) (h : d.length = 4) : (d ++ rest).drop 4 = rest := by
  rw [← h]; exact List.drop_left

/-- Encoding followed by decoding recovers the instruction, for any trailing bytes. -/
theorem register_decode_encode_trailing (ix : RegisterIx) (trailer : Bytes)
    (hk : ix.publicKey.length = mldsa44PkLen)
    (hp : ix.proofOfPossession.length = mldsa44SigLen) :
    decodeRegister (encodeRegister ix ++ trailer) = .ok ix := by
  have hlen : registerInstructionLen ≤ (encodeRegister ix ++ trailer).length := by
    simp [encodeRegister, encU32LE, encLE_length, hk, hp, registerInstructionLen]
    omega
  have hdisc : leVal (encU32LE registerDiscriminant) = registerDiscriminant :=
    leVal_encLE_of_lt 4 _ (by decide)
  have htake : takeExact 4 (encodeRegister ix ++ trailer) =
      some (encU32LE registerDiscriminant, ix.publicKey ++ ix.proofOfPossession ++ trailer) := by
    simp only [encodeRegister, List.append_assoc]
    exact takeExact_append 4 _ _ (by simp [encU32LE, encLE_length])
  have hnl : ¬ (encodeRegister ix ++ trailer).length < registerInstructionLen := by omega
  simp only [decodeRegister, checkInstruction, hnl, ↓reduceIte, htake, hdisc, ↓reduceIte]
  have hd4 : (encodeRegister ix ++ trailer).drop 4 = ix.publicKey ++ (ix.proofOfPossession ++ trailer) := by
    simp only [encodeRegister, List.append_assoc]
    exact drop4_append _ _ (by simp [encU32LE, encLE_length])
  rw [hd4]
  have e1 : (ix.publicKey ++ (ix.proofOfPossession ++ trailer)).take mldsa44PkLen = ix.publicKey := by
    rw [← hk]; exact List.take_left
  have e2 : (ix.publicKey ++ (ix.proofOfPossession ++ trailer)).drop mldsa44PkLen =
      ix.proofOfPossession ++ trailer := by
    rw [← hk]; exact List.drop_left
  have e3 : (ix.proofOfPossession ++ trailer).take mldsa44SigLen = ix.proofOfPossession := by
    rw [← hp]; exact List.take_left
  rw [e1, e2, e3]

/-- Line 110: trailing bytes do not change a successful decode. -/
theorem register_decode_trailing_ignored (ix : RegisterIx) (trailer : Bytes)
    (hk : ix.publicKey.length = mldsa44PkLen)
    (hp : ix.proofOfPossession.length = mldsa44SigLen) :
    decodeRegister (encodeRegister ix ++ trailer) = decodeRegister (encodeRegister ix) := by
  rw [register_decode_encode_trailing ix trailer hk hp]
  have := register_decode_encode_trailing ix [] hk hp
  simpa using this.symm

/-- A successful decode returns exactly the key at offset 4 and the proof at offset 1,316. -/
theorem register_decode_ok_fields (data : Bytes) (ix : RegisterIx)
    (h : decodeRegister data = .ok ix) :
    3736 ≤ data.length ∧ leVal (data.take 4) = 21 ∧
    ix.publicKey = (data.drop 4).take 1312 ∧
    ix.proofOfPossession = ((data.drop 4).drop 1312).take 2420 := by
  unfold decodeRegister at h
  cases hc : checkInstruction data registerDiscriminant registerInstructionLen with
  | some e => rw [hc] at h; cases h
  | none =>
    rw [hc] at h
    cases h
    unfold checkInstruction at hc
    split at hc
    · cases hc
    · rename_i hnl
      cases ht : takeExact 4 data with
      | none => rw [ht] at hc; cases hc
      | some p =>
        obtain ⟨d, rest⟩ := p
        rw [ht] at hc
        simp only at hc
        have hlen := (takeExact_some_length ht).2
        have hdlen := (takeExact_some_length ht).1
        refine ⟨by simp only [registerInstructionLen, mldsa44PkLen, mldsa44SigLen] at hnl; omega, ?_, rfl, rfl⟩
        have hdtake : data.take 4 = d := by
          rw [← hlen, ← hdlen]; exact List.take_left
        rw [hdtake]
        split at hc
        · rename_i heq; exact heq
        · cases hc

/-! ## Registration PDA -/

/-- Decode PDA data: exactly 1,316 bytes starting with `PQF1`. -/
def decodePda (data : Bytes) : Except RegError Bytes :=
  if data.length ≠ pdaLen then .error (.invalidPdaLength data.length pdaLen)
  else
    let d := data.take 4
    if d = pdaDiscriminant then .ok (data.drop 4)
    else .error (.invalidPdaDiscriminant d)

def encodePda (pk : Bytes) : Bytes := pdaDiscriminant ++ pk

theorem encodePda_length (pk : Bytes) (h : pk.length = mldsa44PkLen) :
    (encodePda pk).length = 1316 := by
  simp [encodePda, pdaDiscriminant, h, mldsa44PkLen]

theorem pda_decode_encode (pk : Bytes) (h : pk.length = mldsa44PkLen) :
    decodePda (encodePda pk) = .ok pk := by
  have hl : (encodePda pk).length = pdaLen := by
    simp [encodePda, pdaDiscriminant, h, pdaLen, mldsa44PkLen]
  have ht : (encodePda pk).take 4 = pdaDiscriminant := by simp [encodePda, pdaDiscriminant]
  have hd : (encodePda pk).drop 4 = pk := by simp [encodePda, pdaDiscriminant]
  simp [decodePda, hl, ht, hd]

/-- PDA decoding requires the exact length: 1,315 or 1,317 bytes fail (line 271). -/
theorem pda_decode_exact_length (data : Bytes) (h : data.length ≠ 1316) :
    decodePda data = .error (.invalidPdaLength data.length 1316) := by
  have hne : data.length ≠ pdaLen := h
  have hne' : ¬ data.length = 1316 := h
  simp [decodePda, hne', pdaLen, mldsa44PkLen]

theorem pda_decode_ok_fields (data pk : Bytes) (h : decodePda data = .ok pk) :
    data.length = 1316 ∧ data.take 4 = pdaDiscriminant ∧ pk = data.drop 4 := by
  unfold decodePda at h
  by_cases hl : data.length ≠ pdaLen
  · rw [ite_eq_left hl] at h; cases h
  · rw [ite_eq_right hl] at h
    dsimp only at h
    by_cases hd : data.take 4 = pdaDiscriminant
    · rw [ite_eq_left hd] at h
      cases h
      exact ⟨by simp only [pdaLen, mldsa44PkLen] at hl; exact Decidable.of_not_not hl, hd, rfl⟩
    · rw [ite_eq_right hd] at h; cases h

/-! ## Proof-of-possession message -/

/-- Lines 117-125: `vote_account_pubkey || ml_dsa_44_pubkey`. -/
def popMessage (voteAccount pk : Bytes) : Bytes := voteAccount ++ pk

theorem pop_message_length_1344 (voteAccount pk : Bytes)
    (hv : voteAccount.length = 32) (hk : pk.length = mldsa44PkLen) :
    (popMessage voteAccount pk).length = 1344 := by
  simp [popMessage, hv, hk, mldsa44PkLen]

/-- The PoP message determines both the vote account and the key (lines 506-507:
binding the proof to the vote account stops copying a key and proof elsewhere). -/
theorem pop_message_injective (v1 v2 k1 k2 : Bytes)
    (h1 : v1.length = 32) (h2 : v2.length = 32)
    (h : popMessage v1 k1 = popMessage v2 k2) : v1 = v2 ∧ k1 = k2 := by
  simp only [popMessage] at h
  have ht := congrArg (List.take 32) h
  have hd := congrArg (List.drop 32) h
  have t1 : (v1 ++ k1).take 32 = v1 := by rw [← h1]; exact List.take_left
  have t2 : (v2 ++ k2).take 32 = v2 := by rw [← h2]; exact List.take_left
  have d1 : (v1 ++ k1).drop 32 = k1 := by rw [← h1]; exact List.drop_left
  have d2 : (v2 ++ k2).drop 32 = k2 := by rw [← h2]; exact List.drop_left
  rw [t1, t2] at ht
  rw [d1, d2] at hd
  exact ⟨ht, hd⟩

/-! ## Cadence -/

/-- Lines 191-193: a value set during epoch E is used in epoch E + 2. -/
def keyEffectiveEpoch (registeredIn : Nat) : Nat := registeredIn + 2

/-- Lines 266-267: at the boundary into epoch E, VAT selection builds the admitted set
for epoch E + 1. So the first selection after a write in epoch W happens at the
boundary into W + 1 and builds the set for W + 2. -/
def firstSelectionBoundaryAfter (writtenIn : Nat) : Nat := writtenIn + 1
def setBuiltAtBoundaryInto (e : Nat) : Nat := e + 1

/-- Under the reading that "the next VAT selection" (lines 249-250) is the first
selection boundary after the removal, removal and registration made in the same
epoch take effect in the same epoch. This is an interpretation of the wording,
not a statement of the spec. -/
theorem removal_next_selection_matches_registration_cadence (w : Nat) :
    setBuiltAtBoundaryInto (firstSelectionBoundaryAfter w) = keyEffectiveEpoch w := by
  rfl

end Simd0772Lean
