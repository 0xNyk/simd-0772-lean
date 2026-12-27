/-
  Tracker-level safety.

  A checkpoint released by the tracker lies in the contiguous prefix of epochs
  that each have a stored direct proof. If the caller supplies one directly
  finalized block per epoch of that prefix, and each adjacent pair lies on one
  chain (the conclusion of adjacent-epoch safety), then any two blocks in the
  list lie on one chain, provided `sameChain` is symmetric.

  Symmetry is required because the two released blocks may appear in either
  order. It is an explicit hypothesis, not an axiom.
-/
import Simd0772Lean.Safety
import Simd0772Lean.Tracker

namespace Simd0772Lean

/-- If `highestContiguous` is `some h`, every epoch from activation through `h`
has a stored checkpoint. -/
theorem contiguous_epochs_have_proofs (tr : Tracker) (h : Nat)
    (hh : highestContiguous tr = some h) :
    ∀ e, tr.activation ≤ e → e ≤ h → hasEpoch tr e = true := by
  intro e hlo hhi
  have scan : ∀ fuel start stop,
      contiguousFrom tr fuel start = some stop →
      start ≤ e → e ≤ stop → hasEpoch tr e = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro start stop hs
      simp [contiguousFrom] at hs
    | succ fuel ih =>
      intro start stop hs hse hes
      simp only [contiguousFrom] at hs
      cases hp : hasEpoch tr start with
      | false =>
        simp [hp] at hs
      | true =>
        simp [hp] at hs
        cases hn : contiguousFrom tr fuel (start + 1) with
        | none =>
          simp [hn] at hs
          subst hs
          have : e = start := by omega
          subst this
          exact hp
        | some stop' =>
          simp [hn] at hs
          subst hs
          by_cases heq : e = start
          · subst heq; exact hp
          · exact ih (start + 1) stop' hn (by omega) hes
  exact scan (tr.verified.length + 1) tr.activation h hh hlo hhi

/-- A released checkpoint is stored, and every epoch from activation through
the contiguous height has a stored proof. -/
theorem released_epoch_is_contiguous (tr : Tracker) (c : Checkpoint)
    (hr : released tr c = true) :
    ∃ h, highestContiguous tr = some h ∧ c.epoch ≤ h ∧
      c ∈ tr.verified ∧
      ∀ e, tr.activation ≤ e → e ≤ h → hasEpoch tr e = true := by
  unfold released at hr
  cases hh : highestContiguous tr with
  | none =>
    simp [hh] at hr
  | some h =>
    simp [hh] at hr
    exact ⟨h, rfl, hr.2, hr.1, contiguous_epochs_have_proofs tr h hh⟩

/-- Every listed block lies on one chain with the head, when each adjacent pair
lies on one chain and `sameChain` is reflexive and transitive. -/
theorem mem_on_chain_with_head
    (sameChain : Blk → Blk → Prop)
    (refl : ∀ b, sameChain b b)
    (trans : ∀ a b c, sameChain a b → sameChain b c → sameChain a c)
    (blocks : List Blk)
    (hne : blocks ≠ [])
    (hadj : ∀ i (hi : i + 1 < blocks.length), sameChain blocks[i] blocks[i + 1])
    (b : Blk) (hb : b ∈ blocks) :
    sameChain (blocks.head hne) b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have step : ∀ (n : Nat) (hn : n < blocks.length),
      sameChain blocks[0] blocks[n] := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact refl _
    | succ n ih =>
      intro hn
      exact trans _ _ _ (ih (by omega)) (hadj n hn)
  have hhead : blocks.head hne = blocks[0] := List.head_eq_getElem hne
  rw [hhead]
  exact step i hi

/-- Any two blocks drawn from a contiguous list of directly finalized blocks
lie on one chain. `symm` is required to compare them through the head. -/
theorem tracker_released_blocks_on_one_chain
    (sameChain : Blk → Blk → Prop)
    (refl : ∀ b, sameChain b b)
    (symm : ∀ a b, sameChain a b → sameChain b a)
    (trans : ∀ a b c, sameChain a b → sameChain b c → sameChain a c)
    (blocks : List Blk)
    (hne : blocks ≠ [])
    (hadj : ∀ i (hi : i + 1 < blocks.length), sameChain blocks[i] blocks[i + 1])
    (b1 b2 : Blk)
    (h1 : b1 ∈ blocks) (h2 : b2 ∈ blocks) :
    sameChain b1 b2 :=
  trans _ _ _
    (symm _ _ (mem_on_chain_with_head sameChain refl trans blocks hne hadj b1 h1))
    (mem_on_chain_with_head sameChain refl trans blocks hne hadj b2 h2)

end Simd0772Lean
