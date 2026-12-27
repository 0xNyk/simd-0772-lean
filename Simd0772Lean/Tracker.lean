/-
  Simd0772Lean.Tracker

  Cross-epoch reporting (spec lines 382-396).

  If the verifier lacks a direct proof for any epoch, it withholds post-quantum
  finality for all subsequent epochs and retains the last verified result.
  Only a direct proof for a slot in the missing epoch fills the gap. Late proofs
  let pending epochs be processed in order.

  The tracker stores verified `(epoch, slot, block)` triples. Slot-to-epoch
  binding is an input check: a proof is stored for epoch `E` only if its slot
  lies in `E`. That check is not written as a MUST in the spec; it is the
  `SlotOutsideEpoch` guard of `0xNyk/simd-0772-verifier` v0.2.0.
-/
import Simd0772Lean.Quorum

namespace Simd0772Lean

structure Checkpoint where
  epoch : Nat
  slot : Nat
  block : Nat
  deriving Repr, DecidableEq

structure Tracker where
  activation : Nat
  /-- Verified direct proofs, as checkpoints. -/
  verified : List Checkpoint
  deriving Repr, DecidableEq

def Tracker.empty (activation : Nat) : Tracker := ⟨activation, []⟩

def hasEpoch (t : Tracker) (e : Nat) : Bool := t.verified.any fun c => c.epoch = e

/-- Highest epoch `h` such that every epoch from activation through `h` has a verified proof.
`none` if the activation epoch itself has none. -/
def contiguousFrom (t : Tracker) : Nat → Nat → Option Nat
  | fuel, e =>
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if hasEpoch t e then
        match contiguousFrom t fuel (e + 1) with
        | some h => some h
        | none => some e
      else none

def highestContiguous (t : Tracker) : Option Nat :=
  contiguousFrom t (t.verified.length + 1) t.activation

/-- Highest slot among verified proofs whose epoch is at most the contiguous epoch. -/
def reportable (t : Tracker) : Option Checkpoint :=
  match highestContiguous t with
  | none => none
  | some h =>
    let eligible := t.verified.filter fun c => c.epoch ≤ h
    eligible.foldl (fun best c =>
      match best with
      | none => some c
      | some b => if b.slot < c.slot then some c else some b) none

inductive SubmitError where
  | beforeActivation
  | slotOutsideEpoch
  | rejected
  deriving Repr, DecidableEq

/-- Record a verified proof. `slotInEpoch` is the caller's slot-to-epoch check. -/
def submit (t : Tracker) (c : Checkpoint) (slotInEpoch : Bool) : Except SubmitError Tracker :=
  if c.epoch < t.activation then .error .beforeActivation
  else if !slotInEpoch then .error .slotOutsideEpoch
  else .ok { t with verified := t.verified ++ [c] }

def withheld (t : Tracker) (c : Checkpoint) : Bool :=
  match highestContiguous t with
  | none => true
  | some h => decide (h < c.epoch)

/-- A proof whose slot is outside the claimed epoch is rejected, so it cannot fill that epoch's gap. -/
theorem proof_slot_must_belong_to_epoch (t : Tracker) (c : Checkpoint)
    (hact : ¬ c.epoch < t.activation) :
    submit t c false = .error .slotOutsideEpoch := by
  simp [submit, hact]

theorem submit_records (t : Tracker) (c : Checkpoint)
    (hact : ¬ c.epoch < t.activation) :
    submit t c true = .ok { t with verified := t.verified ++ [c] } := by
  simp [submit, hact]

/-! ## Gap behaviour on concrete sequences -/

def cp (epoch slot block : Nat) : Checkpoint := ⟨epoch, slot, block⟩

/-- Epoch 10 is verified, epoch 12 arrives before epoch 11: epoch 12 is withheld and
the reportable checkpoint stays at slot 1050. -/
theorem gap_withholds_later_epochs :
    let t0 := Tracker.empty 10
    let t1 := { t0 with verified := [cp 10 1050 1] }
    let t2 := { t1 with verified := t1.verified ++ [cp 12 1204 2] }
    reportable t1 = some (cp 10 1050 1) ∧
    withheld t2 (cp 12 1204 2) = true ∧
    reportable t2 = some (cp 10 1050 1) := by
  decide

/-- The late epoch-11 proof releases the pending epoch 12, and the reportable slot
advances to 1204. -/
theorem late_proof_releases_pending_in_order :
    let t := Tracker.empty 10
    let t := { t with verified := [cp 10 1050 1, cp 12 1204 2, cp 11 1199 3] }
    withheld t (cp 11 1199 3) = false ∧
    highestContiguous t = some 12 ∧
    reportable t = some (cp 12 1204 2) := by
  decide

/-- Reportable slot does not decrease across these three submissions. -/
theorem reportable_monotone_in_slot :
    let t0 := Tracker.empty 10
    let t1 := { t0 with verified := [cp 10 1050 1] }
    let t2 := { t1 with verified := t1.verified ++ [cp 12 1204 2] }
    let t3 := { t2 with verified := t2.verified ++ [cp 11 1199 3] }
    (reportable t1).map (·.slot) = some 1050 ∧
    (reportable t2).map (·.slot) = some 1050 ∧
    (reportable t3).map (·.slot) = some 1204 := by
  decide

/-- qavvi late-rotation sequence, at the tracker level:
epoch 10 slot 1050, then epoch 12 slot 1204 withheld, then epoch 11 slot 1199
releases 1204. Key rotation is a verifier input, checked by the differential
harness; the tracker only sees whether each submitted proof verified. -/
theorem qavvi_late_rotation_sequence :
    let t1 : Tracker := ⟨10, [cp 10 1050 1]⟩
    let t2 : Tracker := ⟨10, [cp 10 1050 1, cp 12 1204 2]⟩
    let t3 : Tracker := ⟨10, [cp 10 1050 1, cp 12 1204 2, cp 11 1199 3]⟩
    reportable t1 = some (cp 10 1050 1) ∧
    reportable t2 = some (cp 10 1050 1) ∧
    withheld t2 (cp 12 1204 2) = true ∧
    reportable t3 = some (cp 12 1204 2) ∧
    highestContiguous t3 = some 12 := by
  decide

/-- A permanent gap stops reporting: epoch 11 never arrives, so epoch 12 stays withheld. -/
theorem permanent_gap_stops_reporting :
    let t : Tracker := ⟨10, [cp 10 1050 1, cp 12 1204 2, cp 13 1300 3]⟩
    highestContiguous t = some 10 ∧ reportable t = some (cp 10 1050 1) := by
  decide


/-- With epoch 10 proved and epoch 12 proved, but no proof for epoch 11,
the later checkpoint is withheld. This is the reporting consequence of
`gap_allows_conflicting_direct_proofs`. -/
theorem gap_fork_later_epoch_withheld :
    let tr : Tracker := ⟨10, [cp 10 1050 1, cp 12 1250 2]⟩
    highestContiguous tr = some 10 ∧
    withheld tr (cp 12 1250 2) = true ∧
    reportable tr = some (cp 10 1050 1) := by
  decide

/-- A checkpoint is released when it is stored and its epoch is inside the
contiguous prefix starting at activation. -/
def released (tr : Tracker) (c : Checkpoint) : Bool :=
  tr.verified.contains c &&
    match highestContiguous tr with
    | none => false
    | some h => decide (c.epoch ≤ h)

end Simd0772Lean

