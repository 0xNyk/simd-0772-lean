/-
  Simd0772Lean.Wire

  Version 2 consensus envelope datagrams carrying post-quantum finalization
  votes, and the 40-byte signed message `M`.

  Spec pin: merge commit 22a89cbdb526db9f08ec05e5cc3f813ade5e5568.
  Lines 305-340 (layout, chunk ranges, drop rules, peer resolution),
  342-353 (signature message).

  Decoding follows the order used by `0xNyk/simd-0772-verifier` v0.2.0:
  header length, version, chunk index, exact datagram length, shred version.
  The spec's drop sentence (lines 331-333) names only length and
  shred_version; rejecting version ≠ 2 and chunk_index ∉ {0, 1, 2} follows
  the MUST statements on lines 315-316.
-/
import Simd0772Lean.Bytes

namespace Simd0772Lean

def envelopeVersion : Nat := 2
def headerLen : Nat := 44
def chunk0SigLen : Nat := 1080
def chunk1SigLen : Nat := 1080
def chunk2SigLen : Nat := 260

/-- Signature byte range `[start, stop)` carried by `chunk_index` (lines 325-329). -/
def chunkSigRange : Nat → Option (Nat × Nat)
  | 0 => some (0, 1080)
  | 1 => some (1080, 2160)
  | 2 => some (2160, 2420)
  | _ => none

def expectedPayloadLen (idx : Nat) : Option Nat :=
  (chunkSigRange idx).map fun r => r.2 - r.1

def expectedDatagramLen (idx : Nat) : Option Nat :=
  (expectedPayloadLen idx).map fun n => headerLen + n

theorem expected_datagram_lengths :
    expectedDatagramLen 0 = some 1124 ∧ expectedDatagramLen 1 = some 1124 ∧
    expectedDatagramLen 2 = some 304 := by
  decide

/-- Lines 325-329: the three ranges cover exactly the 2,420 signature bytes,
with no gap and no overlap. -/
theorem chunk_ranges_partition_signature :
    chunkSigRange 0 = some (0, 1080) ∧
    chunkSigRange 1 = some (1080, 2160) ∧
    chunkSigRange 2 = some (2160, 2420) ∧
    (1080 - 0) + (2160 - 1080) + (2420 - 2160) = mldsa44SigLen ∧
    (∀ i, 3 ≤ i → chunkSigRange i = none) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  match i, hi with
  | n + 3, _ => rfl

/-- Constructive replacement for `List.take_add`, whose library proof depends on
`Classical.choice`. -/
theorem take_add_constructive {α : Type} : ∀ (l : List α) (i j : Nat),
    l.take (i + j) = l.take i ++ (l.drop i).take j
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | x :: xs, i + 1, j => by
    simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons]
    rw [take_add_constructive xs i j]
    simp

/-- Splitting a 2,420-byte signature at the chunk boundaries and concatenating
the three pieces gives back the signature. -/
theorem chunk_split_concat (sig : Bytes) (h : sig.length = mldsa44SigLen) :
    sig.take 1080 ++ (sig.drop 1080).take 1080 ++ (sig.drop 2160).take 260 = sig := by
  have e1 : sig.take 1080 ++ (sig.drop 1080).take 1080 = sig.take 2160 := by
    have := take_add_constructive (l := sig) (i := 1080) (j := 1080)
    simpa using this.symm
  have e2 : sig.take 2160 ++ (sig.drop 2160).take 260 = sig.take 2420 := by
    have := take_add_constructive (l := sig) (i := 2160) (j := 260)
    simpa using this.symm
  rw [e1, e2]
  have h3 : sig.length ≤ 2420 := by simp [mldsa44SigLen] at h; omega
  exact List.take_of_length_le h3

inductive WireError where
  | headerTooShort (actual expected : Nat)
  | unsupportedVersion (got : Nat)
  | invalidChunkIndex (got : Nat)
  | invalidDatagramLength (chunkIndex actual expected : Nat)
  | shredVersionMismatch (got expected : Nat)
  deriving Repr, DecidableEq

structure VoteChunk where
  version : Nat
  chunkIndex : Nat
  shredVersion : Nat
  slot : Nat
  blockId : Bytes
  payload : Bytes
  deriving Repr, DecidableEq

def encodeChunk (c : VoteChunk) : Bytes :=
  UInt8.ofNat c.version :: UInt8.ofNat c.chunkIndex ::
    encU16LE c.shredVersion ++ encU64LE c.slot ++ c.blockId ++ c.payload

/-- Decode one datagram against the receiver's shred version. -/
def decodeChunk (d : Bytes) (expectedShred : Nat) : Except WireError VoteChunk :=
  if d.length < headerLen then .error (.headerTooShort d.length headerLen)
  else if (d.getD 0 0).toNat ≠ envelopeVersion then .error (.unsupportedVersion (d.getD 0 0).toNat)
  else
    match expectedDatagramLen (d.getD 1 0).toNat with
    | none => .error (.invalidChunkIndex (d.getD 1 0).toNat)
    | some expected =>
      if d.length ≠ expected then
        .error (.invalidDatagramLength (d.getD 1 0).toNat d.length expected)
      else if leVal ((d.drop 2).take 2) ≠ expectedShred then
        .error (.shredVersionMismatch (leVal ((d.drop 2).take 2)) expectedShred)
      else
        .ok ⟨(d.getD 0 0).toNat, (d.getD 1 0).toNat, leVal ((d.drop 2).take 2),
          leVal ((d.drop 4).take 8), (d.drop 12).take 32, d.drop 44⟩

theorem encodeChunk_length (c : VoteChunk) (hb : c.blockId.length = 32) :
    (encodeChunk c).length = 44 + c.payload.length := by
  simp [encodeChunk, encU16LE, encU64LE, encLE_length, hb]
  omega

theorem encodeChunk_getD0 (c : VoteChunk) : (encodeChunk c).getD 0 0 = UInt8.ofNat c.version := rfl
theorem encodeChunk_getD1 (c : VoteChunk) : (encodeChunk c).getD 1 0 = UInt8.ofNat c.chunkIndex := rfl

theorem u8_toNat_ofNat_of_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; omega

/-- Field projections of an encoded chunk. -/
theorem encodeChunk_fields (c : VoteChunk)
    (hb : c.blockId.length = 32) (hs : c.shredVersion < 65536) (hslot : c.slot < 2 ^ 64) :
    leVal (((encodeChunk c).drop 2).take 2) = c.shredVersion ∧
    leVal (((encodeChunk c).drop 4).take 8) = c.slot ∧
    ((encodeChunk c).drop 12).take 32 = c.blockId ∧
    (encodeChunk c).drop 44 = c.payload := by
  have hshape : encodeChunk c =
      UInt8.ofNat c.version :: UInt8.ofNat c.chunkIndex ::
        (encU16LE c.shredVersion ++ (encU64LE c.slot ++ (c.blockId ++ c.payload))) := by
    simp [encodeChunk, List.append_assoc]
  have l2 : (encU16LE c.shredVersion).length = 2 := encLE_length 2 _
  have l8 : (encU64LE c.slot).length = 8 := encLE_length 8 _
  have d2 : (encodeChunk c).drop 2 = encU16LE c.shredVersion ++ (encU64LE c.slot ++ (c.blockId ++ c.payload)) := by
    rw [hshape]; rfl
  have d4 : (encodeChunk c).drop 4 = encU64LE c.slot ++ (c.blockId ++ c.payload) := by
    rw [show (4 : Nat) = 2 + 2 from rfl, ← List.drop_drop, d2, List.drop_left' l2]
  have d12 : (encodeChunk c).drop 12 = c.blockId ++ c.payload := by
    have := congrArg (List.drop 8) d4
    rw [List.drop_drop, List.drop_left' l8] at this
    exact this
  have d44 : (encodeChunk c).drop 44 = c.payload := by
    have := congrArg (List.drop 32) d12
    rw [List.drop_drop, List.drop_left' hb] at this
    exact this
  refine ⟨?_, ?_, ?_, d44⟩
  · rw [d2, List.take_left' l2]
    exact leVal_encLE_of_lt 2 _ (by simpa using hs)
  · rw [d4, List.take_left' l8]
    exact leVal_encLE_of_lt 8 _ (by simpa using hslot)
  · rw [d12, ← hb]; exact List.take_left

/-- Well-formedness of a chunk as a sender may produce it. -/
structure ChunkWf (c : VoteChunk) : Prop where
  version : c.version = 2
  index : c.chunkIndex < 3
  shred : c.shredVersion < 65536
  slot : c.slot < 2 ^ 64
  blockId : c.blockId.length = 32
  payload : some c.payload.length = expectedPayloadLen c.chunkIndex

theorem expectedDatagramLen_of_lt3 (i : Nat) (h : i < 3) : (expectedDatagramLen i).isSome := by
  match i, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- Encoding then decoding returns the chunk, when the receiver uses the same shred version. -/
theorem chunk_decode_encode (c : VoteChunk) (h : ChunkWf c) :
    decodeChunk (encodeChunk c) c.shredVersion = .ok c := by
  obtain ⟨hv, hi, hs, hslot, hb, hp⟩ := h
  have hlen := encodeChunk_length c hb
  have hexp : expectedDatagramLen c.chunkIndex = some (44 + c.payload.length) := by
    simp [expectedDatagramLen, ← hp, headerLen]
  have hnl : ¬ (encodeChunk c).length < headerLen := by rw [hlen]; simp [headerLen]
  have hver : ((encodeChunk c).getD 0 0).toNat = 2 := by
    rw [encodeChunk_getD0, u8_toNat_ofNat_of_lt _ (by omega), hv]
  have hidx : ((encodeChunk c).getD 1 0).toNat = c.chunkIndex := by
    rw [encodeChunk_getD1, u8_toNat_ofNat_of_lt _ (by omega)]
  obtain ⟨f1, f2, f3, f4⟩ := encodeChunk_fields c hb hs hslot
  unfold decodeChunk
  rw [ite_eq_right hnl]
  simp only [hver, ne_eq, hidx, hexp]
  have hlenEq : ¬ (encodeChunk c).length ≠ 44 + c.payload.length := by simp [hlen]
  rw [ite_eq_right hlenEq]
  simp only [f1, f2, f3, f4]
  obtain ⟨v, i, sh, sl, bid, pl⟩ := c
  subst hv
  rfl

/-- Inversion: a successful decode exposes every check and every field. -/
theorem decodeChunk_ok_inv (d : Bytes) (sv : Nat) (c : VoteChunk)
    (h : decodeChunk d sv = .ok c) :
    44 ≤ d.length ∧ (d.getD 0 0).toNat = 2 ∧
    expectedDatagramLen (d.getD 1 0).toNat = some d.length ∧
    leVal ((d.drop 2).take 2) = sv ∧
    c = ⟨(d.getD 0 0).toNat, (d.getD 1 0).toNat, leVal ((d.drop 2).take 2),
          leVal ((d.drop 4).take 8), (d.drop 12).take 32, d.drop 44⟩ := by
  unfold decodeChunk at h
  by_cases hshort : d.length < headerLen
  · rw [ite_eq_left hshort] at h; cases h
  · rw [ite_eq_right hshort] at h
    by_cases hver : (d.getD 0 0).toNat ≠ envelopeVersion
    · rw [ite_eq_left hver] at h; cases h
    · rw [ite_eq_right hver] at h
      generalize hx : expectedDatagramLen (d.getD 1 0).toNat = m at h
      cases m with
      | none => cases h
      | some expected =>
        dsimp at h
        by_cases hlen : d.length ≠ expected
        · rw [ite_eq_left hlen] at h; cases h
        · rw [ite_eq_right hlen] at h
          by_cases hsh : leVal ((d.drop 2).take 2) ≠ sv
          · rw [ite_eq_left hsh] at h; cases h
          · rw [ite_eq_right hsh] at h
            cases h
            refine ⟨by simp [headerLen] at hshort; omega, Decidable.of_not_not hver, ?_,
              Decidable.of_not_not hsh, rfl⟩
            have : d.length = expected := Decidable.of_not_not hlen
            rw [this]

/-- Decoding succeeds only for a datagram of the exact length for its index, with
version 2 and the receiver's shred version (lines 315-316, 331-333). -/
theorem chunk_decode_exact_length (d : Bytes) (sv : Nat) (c : VoteChunk)
    (h : decodeChunk d sv = .ok c) :
    44 ≤ d.length ∧ c.version = 2 ∧ c.chunkIndex < 3 ∧
    some d.length = expectedDatagramLen c.chunkIndex ∧ c.shredVersion = sv ∧
    c.payload.length + 44 = d.length := by
  obtain ⟨h1, h2, h3, h4, hc⟩ := decodeChunk_ok_inv d sv c h
  subst hc
  have hidx3 : (d.getD 1 0).toNat < 3 := by
    match hi : (d.getD 1 0).toNat, h3 with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | n + 3, h3 => simp [expectedDatagramLen, expectedPayloadLen, chunkSigRange] at h3
  refine ⟨h1, h2, hidx3, ?_, h4, ?_⟩
  · simp only; rw [h3]
  · simp only [List.length_drop]; omega

/-- Decoding then encoding recovers the datagram bytes. -/
theorem chunk_encode_decode (d : Bytes) (sv : Nat) (c : VoteChunk)
    (h : decodeChunk d sv = .ok c) : encodeChunk c = d := by
  obtain ⟨h1, h2, h3, h4, hc⟩ := decodeChunk_ok_inv d sv c h
  subst hc
  cases d with
  | nil => simp at h1
  | cons b0 t =>
    cases t with
    | nil => simp at h1
    | cons b1 t2 =>
      simp only [encodeChunk, List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons,
        List.drop_zero]
      have e0 : UInt8.ofNat b0.toNat = b0 := UInt8.ofNat_toNat
      have e1 : UInt8.ofNat b1.toNat = b1 := UInt8.ofNat_toNat
      rw [e0, e1]
      have ht2 : 42 ≤ t2.length := by simp at h1; omega
      have hs2 : (t2.take 2).length = 2 := by simp; omega
      have hs8 : ((t2.drop 2).take 8).length = 8 := by simp; omega
      have r2 : encU16LE (leVal (t2.take 2)) = t2.take 2 := by
        have := encLE_leVal (t2.take 2); rw [hs2] at this; exact this
      have r8 : encU64LE (leVal (List.take 8 (List.drop 2 t2))) = List.take 8 (List.drop 2 t2) := by
        have := encLE_leVal (List.take 8 (List.drop 2 t2)); rw [hs8] at this; exact this
      rw [r2, r8]
      have hsplit : t2.take 2 ++ ((t2.drop 2).take 8 ++ ((t2.drop 10).take 32 ++ t2.drop 42)) = t2 := by
        have d10 : t2.drop 10 = (t2.drop 2).drop 8 := (List.drop_drop (i := 8) (j := 2)).symm
        have d42 : t2.drop 42 = (t2.drop 10).drop 32 := (List.drop_drop (i := 32) (j := 10)).symm
        rw [d42, List.take_append_drop, d10, List.take_append_drop, List.take_append_drop]
      simp only [List.append_assoc]
      exact congrArg (fun t => b0 :: b1 :: t) hsplit

/-! ## Signed message -/

/-- Lines 344-350: context `"ALPENGLOW_PQF"` (13 ASCII bytes). -/
def pqfContext : Bytes :=
  [0x41, 0x4c, 0x50, 0x45, 0x4e, 0x47, 0x4c, 0x4f, 0x57, 0x5f, 0x50, 0x51, 0x46]

theorem pqfContext_length : pqfContext.length = 13 := rfl

/-- `M = slot u64 LE || block_id`. It carries neither the vote account nor the epoch. -/
def signingMessage (slot : Nat) (blockId : Bytes) : Bytes := encU64LE slot ++ blockId

theorem signing_message_length_40 (slot : Nat) (blockId : Bytes) (h : blockId.length = 32) :
    (signingMessage slot blockId).length = 40 := by
  simp [signingMessage, encU64LE, encLE_length, h]

/-- `M` determines the slot and the block ID, and nothing else is signed. -/
theorem signing_message_injective (s1 s2 : Nat) (b1 b2 : Bytes)
    (hs1 : s1 < 2 ^ 64) (hs2 : s2 < 2 ^ 64) (_hb1 : b1.length = 32) (_hb2 : b2.length = 32)
    (h : signingMessage s1 b1 = signingMessage s2 b2) : s1 = s2 ∧ b1 = b2 := by
  simp only [signingMessage] at h
  have l1 : (encU64LE s1).length = 8 := encLE_length 8 _
  have l2 : (encU64LE s2).length = 8 := encLE_length 8 _
  have ht := congrArg (List.take 8) h
  have hd := congrArg (List.drop 8) h
  have t1 : (encU64LE s1 ++ b1).take 8 = encU64LE s1 := by rw [← l1]; exact List.take_left
  have t2 : (encU64LE s2 ++ b2).take 8 = encU64LE s2 := by rw [← l2]; exact List.take_left
  have d1 : (encU64LE s1 ++ b1).drop 8 = b1 := by rw [← l1]; exact List.drop_left
  have d2 : (encU64LE s2 ++ b2).drop 8 = b2 := by rw [← l2]; exact List.drop_left
  rw [t1, t2] at ht
  rw [d1, d2] at hd
  refine ⟨?_, hd⟩
  have v := congrArg leVal ht
  simp only [encU64LE] at v
  rw [leVal_encLE_of_lt 8 _ (by simpa using hs1), leVal_encLE_of_lt 8 _ (by simpa using hs2)] at v
  exact v

end Simd0772Lean
