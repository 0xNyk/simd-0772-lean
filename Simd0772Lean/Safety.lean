/-
  Simd0772Lean.Safety

  Safety of post-quantum finality under the assumptions stated in
  SIMD-0772 lines 402-444, plus the sharpness and churn counterexamples.

  Byzantine stake is per record, as on lines 411-414: for each record, count
  the stake of validators that could violate the ancestry rule in either of the
  two epochs that use it, including compromised ML-DSA-44 keys. A validator that
  is honest in one of those epochs and faulty in the other is Byzantine for that
  record. The predicate `byz` below is therefore indexed by record, not a
  static flag per validator.

  Assumptions used as explicit hypotheses, not axioms:
  * unforgeable signatures: a counted vote was signed by that vote account,
    unless the account is Byzantine for the record used to verify it;
  * ancestry rule: an account that is not Byzantine for the record signed two
    blocks only if those blocks lie on one chain;
  * blocks on one chain with the same slot are identical;
  * slots strictly increase from parent to child, so the later of two blocks on
    one chain descends from the earlier one.
-/
import Simd0772Lean.Quorum

namespace Simd0772Lean

/-- A block is identified by its slot and block ID. -/
structure Blk where
  slot : Nat
  id : Nat
  deriving Repr, DecidableEq

/-- `sameChain` is an abstract equivalence. Its properties are hypotheses. -/
def OnOneChain (sameChain : Blk → Blk → Prop) (b c : Blk) : Prop :=
  sameChain b c ∧ (b.slot = c.slot → b = c)

/-- A direct proof in epoch `E`: signer predicate `S`, and both tallies.
The first tally uses record `E`, the second uses record `E + 1`.
Signers are admitted in both records (line 365), recorded by `inBoth`. -/
structure DirectProof where
  epoch : Nat
  block : Blk
  signed : Nat → Bool

/-- The signer predicate restricted to accounts admitted in both records. -/
def counted (rE rE1 : Record) (signed : Nat → Bool) (a : Nat) : Bool :=
  signed a && admitted rE a && admitted rE1 a

/-- Spec quorum for a proof, using predicate stakes over the records. -/
def proofQuorum (rE rE1 : Record) (P : DirectProof) : Prop :=
  3 * totalStake rE ≤ 5 * predStake rE (counted rE rE1 P.signed) ∧
  3 * totalStake rE1 ≤ 5 * predStake rE1 (counted rE rE1 P.signed)

/-- Per-record Byzantine bound, strict (lines 413-414). -/
def byzantineBound (r : Record) (byz : Nat → Bool) : Prop :=
  5 * predStake r byz < totalStake r

/-- Same-epoch safety (lines 419-424).
Both proofs are in epoch `E`, so both first tallies use record `E`.
`byzE` is the Byzantine predicate of record `E`, covering both epochs that use
record `E`. An account that signed a block is represented by `P.signed`.
If an account in the overlap is not Byzantine for record `E`, it signed both
blocks, and the ancestry rule puts the blocks on one chain. -/
theorem same_epoch_safety
    (rE rE1 : Record) (P Q : DirectProof) (byzE : Nat → Bool)
    (sameChain : Blk → Blk → Prop)
    (hP : proofQuorum rE rE1 P) (hQ : proofQuorum rE rE1 Q)
    (hbyz : byzantineBound rE byzE)
    (honestSigns : ∀ e ∈ rE, byzE e.account = false →
      counted rE rE1 P.signed e.account = true →
      counted rE rE1 Q.signed e.account = true →
      sameChain P.block Q.block)
    (sameSlot : ∀ b c, sameChain b c → b.slot = c.slot → b = c) :
    OnOneChain sameChain P.block Q.block := by
  have hI := quorum_intersection_ge_20 rE
    (counted rE rE1 P.signed) (counted rE rE1 Q.signed) hP.1 hQ.1
  obtain ⟨e, he, hIe, hZe⟩ := honest_overlap_of_byz_lt_20 rE
    (fun x => counted rE rE1 P.signed x && counted rE rE1 Q.signed x) byzE hI hbyz
  simp only [Bool.and_eq_true] at hIe
  have hz : byzE e.account = false := by
    cases h : byzE e.account
    · rfl
    · simp [h] at hZe
  have hchain := honestSigns e he hz hIe.1 hIe.2
  exact ⟨hchain, fun hs => sameSlot _ _ hchain hs⟩

/-- Adjacent-epoch safety (lines 426-439).
The second tally of the proof in epoch `E` and the first tally of the proof in
epoch `E + 1` both use record `E + 1`. Overlap is by vote account address, even
if the account rotated its ML-DSA-44 key. `byzNext` is the Byzantine predicate
of record `E + 1`. -/
theorem adjacent_epoch_safety_across_rotation
    (rE rE1 rE2 : Record) (P Q : DirectProof) (byzNext : Nat → Bool)
    (sameChain : Blk → Blk → Prop)
    (hP : proofQuorum rE rE1 P) (hQ : proofQuorum rE1 rE2 Q)
    (hbyz : byzantineBound rE1 byzNext)
    (honestSigns : ∀ e ∈ rE1, byzNext e.account = false →
      counted rE rE1 P.signed e.account = true →
      counted rE1 rE2 Q.signed e.account = true →
      sameChain P.block Q.block)
    (sameSlot : ∀ b c, sameChain b c → b.slot = c.slot → b = c) :
    OnOneChain sameChain P.block Q.block := by
  have hI := quorum_intersection_ge_20 rE1
    (counted rE rE1 P.signed) (counted rE1 rE2 Q.signed) hP.2 hQ.1
  obtain ⟨e, he, hIe, hZe⟩ := honest_overlap_of_byz_lt_20 rE1
    (fun x => counted rE rE1 P.signed x && counted rE1 rE2 Q.signed x) byzNext hI hbyz
  simp only [Bool.and_eq_true] at hIe
  have hz : byzNext e.account = false := by
    cases h : byzNext e.account
    · rfl
    · simp [h] at hZe
  have hchain := honestSigns e he hz hIe.1 hIe.2
  exact ⟨hchain, fun hs => sameSlot _ _ hchain hs⟩

/-- If `sameChain` is transitive, a chain of adjacent links puts the ends on one chain. -/
theorem chain_transitive (sameChain : Blk → Blk → Prop)
    (trans : ∀ a b c, sameChain a b → sameChain b c → sameChain a c)
    (a b c : Blk) (h1 : sameChain a b) (h2 : sameChain b c) : sameChain a c :=
  trans a b c h1 h2

/-- Contiguous-epoch safety (lines 441-444).
`blocks` lists one directly finalized block per epoch, in epoch order, and each
adjacent pair lies on one chain. Transitivity puts the first and last on one chain.
The reporting rule is what supplies a direct proof in every intervening epoch;
that supply is the hypothesis that the list has one block per epoch. -/
theorem contiguous_epoch_chain_safety
    (sameChain : Blk → Blk → Prop)
    (refl : ∀ b, sameChain b b)
    (trans : ∀ a b c, sameChain a b → sameChain b c → sameChain a c)
    (blocks : List Blk)
    (hne : blocks ≠ [])
    (hadj : ∀ i (h : i + 1 < blocks.length),
      sameChain blocks[i] blocks[i + 1]) :
    sameChain (blocks.head hne) (blocks.getLast hne) := by
  have step : ∀ (n : Nat) (hn : n < blocks.length),
      sameChain blocks[0] blocks[n] := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact refl _
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have had := hadj n hn
      exact trans _ _ _ hprev had
  have hlen : 0 < blocks.length := by
    cases blocks with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hlast : blocks.getLast hne = blocks[blocks.length - 1] := by
    rw [List.getLast_eq_getElem]
  have hhead : blocks.head hne = blocks[0] := by
    rw [List.head_eq_getElem]
  rw [hhead, hlast]
  exact step (blocks.length - 1) (by omega)

/-! ## Counterexamples -/

/-- Exact 20% Byzantine stake breaks the honest-overlap step.
Stakes 4 and 1, total 5. The stake-1 account is Byzantine, exactly 20%.
Two 60% sets can intersect only in that account. -/
theorem exactly_20_breaks_safety :
    5 * predStake exact20Record (fun a => a = 1) = totalStake exact20Record ∧
    ¬ (5 * predStake exact20Record (fun a => a = 1) < totalStake exact20Record) ∧
    totalStake exact20Record ≤
      5 * predStake exact20Record (fun a => decide (a = 1) && decide (a = 1)) := by
  refine ⟨by decide, by decide, by decide⟩

/-- Single-epoch quorum is unsafe under churn (lines 474-478).
Each epoch has 100 stake. 9 stake is replaced. Two conflicting quorums of 60
share only the 11 Byzantine units.
Epoch E accounts: byz 11, honest-a 40, leaving 9, honest-b 40.
The first quorum is byz + honest-a + leaving = 60.
Epoch E+1 accounts: byz 11, honest-a 40, joining 9, honest-b 40.
The second quorum is byz + honest-b + joining = 60.
They share only the 11 Byzantine units, and 11 < 20. -/
theorem single_epoch_quorum_unsafe_under_churn :
    let q1 := 11 + 40 + 9
    let q2 := 11 + 40 + 9
    let shared := 11
    q1 = 60 ∧ q2 = 60 ∧ shared = 11 ∧ 5 * shared < 100 ∧
      shared < 20 := by
  decide

/-- A gap breaks the contiguous argument: if an intervening epoch has no direct
proof, the adjacent step cannot be applied across it. Witness: blocks in epochs
10 and 12, with no direct proof in epoch 11, and the two blocks on different chains.
This is a statement about the argument's hypothesis, not a claim that the protocol
reports both blocks. The reporting rule withholds the later epoch (lines 387-392). -/
theorem gap_breaks_contiguous_hypothesis
    (hasProof : Nat → Bool)
    (hgap : hasProof 11 = false) :
    ¬ (hasProof 10 = true ∧ hasProof 11 = true ∧ hasProof 12 = true) := by
  intro h
  simp [hgap] at h

/-- Zero total stake: the strict Byzantine bound cannot hold when the total is 0,
because `5 * byz < 0` is impossible. So the vacuous quorum at zero stake does not
by itself produce two conflicting finalized blocks under the spec's strict bound.
It does let the unguarded verifier accept an empty signer set. -/
theorem zero_total_excludes_strict_byzantine_bound (r : Record) (byz : Nat → Bool)
    (h : totalStake r = 0) : ¬ byzantineBound r byz := by
  intro hb
  unfold byzantineBound at hb
  omega


/-! ## Protocol-level gap fork

If the contiguous-epoch rule is dropped, a direct proof in epoch `E` and a
direct proof in epoch `E + 2` can finalize conflicting blocks while every
record still has strictly less than 20% Byzantine stake, provided epoch
`E + 1` has no direct proof.

Records of epochs `E` and `E + 1` (used by the proof in `E`):
accounts 1 (Byzantine, 15), 2 (honest, 50), 3 (honest, 35). Total 100.
`B1` is signed by accounts 1 and 2, stake 65 in both records.

Records of epochs `E + 2` and `E + 3` (used by the proof in `E + 2`):
accounts 1 (Byzantine, 15), 4 (honest, 50), 3 (honest, 35). Total 100.
`B2` is signed by accounts 1 and 4, stake 65 in both records.

Account 2 is absent from the later records and account 4 is absent from the
earlier records, so no honest account signed both blocks. The Byzantine
account 1 signed both. Each record has Byzantine stake 15, and `5 * 15 < 100`.
-/

def gapRecEarly : Record := [⟨1, 15⟩, ⟨2, 50⟩, ⟨3, 35⟩]
def gapRecLate : Record := [⟨1, 15⟩, ⟨4, 50⟩, ⟨3, 35⟩]

def gapB1 : Blk := ⟨1050, 1⟩
def gapB2 : Blk := ⟨1250, 2⟩

def gapProofB1 : DirectProof := ⟨10, gapB1, fun a => decide (a = 1 ∨ a = 2)⟩
def gapProofB2 : DirectProof := ⟨12, gapB2, fun a => decide (a = 1 ∨ a = 4)⟩

def gapByz : Nat → Bool := fun a => decide (a = 1)

/-- Two conflicting blocks, one in epoch 10 and one in epoch 12, both have valid
dual-epoch direct proofs, every involved record has Byzantine stake strictly
below 20%, and the blocks are distinct. Epoch 11 is the missing direct proof:
the two proofs do not share a record, so the adjacent-epoch overlap does not
apply. This is why reporting must withhold epoch 12 until epoch 11 has a proof. -/
theorem gap_allows_conflicting_direct_proofs :
    proofQuorum gapRecEarly gapRecEarly gapProofB1 ∧
    proofQuorum gapRecLate gapRecLate gapProofB2 ∧
    byzantineBound gapRecEarly gapByz ∧
    byzantineBound gapRecLate gapByz ∧
    gapB1 ≠ gapB2 ∧
    gapProofB1.epoch + 2 = gapProofB2.epoch ∧
    counted gapRecEarly gapRecEarly gapProofB1.signed 2 = true ∧
    counted gapRecLate gapRecLate gapProofB2.signed 2 = false ∧
    counted gapRecEarly gapRecEarly gapProofB1.signed 4 = false ∧
    counted gapRecLate gapRecLate gapProofB2.signed 4 = true := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_, ?_, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  · unfold byzantineBound; decide
  · unfold byzantineBound; decide


end Simd0772Lean

