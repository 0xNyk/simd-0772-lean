/-
  Simd0772Lean.Admission

  The VAT unique-key rule (spec lines 261-278) and the activation delay
  (lines 280-289).

  Input: the vote accounts that remain after the registration-PDA check
  (lines 269-271, modelled in `Registration.decodePda`) and after the existing
  eligibility filters (line 272). The rule counts, for each distinct 1,312-byte
  key, how many of those accounts register it, and excludes every account whose
  key is shared, before ranking by stake (lines 273-276).

  Not modelled: SIMD-0357 ranking, the PDA address derivation, and ownership.
-/
import Simd0772Lean.Bytes

namespace Simd0772Lean

structure Candidate where
  account : Bytes
  key : Bytes
  stake : Nat
  deriving Repr, DecidableEq

/-- Number of entries of `eligible` that register `key`. -/
def keyUses (eligible : List Candidate) (key : Bytes) : Nat :=
  (eligible.filter fun c => c.key = key).length

/-- Lines 273-276: keep an account only if its key is registered by exactly one
remaining eligible account. -/
def excludeSharedKeys (eligible : List Candidate) : List Candidate :=
  eligible.filter fun c => keyUses eligible c.key = 1

theorem mem_excludeSharedKeys (eligible : List Candidate) (c : Candidate) :
    c ∈ excludeSharedKeys eligible ↔ c ∈ eligible ∧ keyUses eligible c.key = 1 := by
  simp [excludeSharedKeys]

theorem keyUses_pos_of_mem (eligible : List Candidate) (c : Candidate) (h : c ∈ eligible) :
    1 ≤ keyUses eligible c.key := by
  unfold keyUses
  have : c ∈ eligible.filter (fun x => x.key = c.key) := by simp [h]
  exact List.length_pos_of_mem this

/-- Two distinct members that satisfy `p` force the filtered length to be at least 2. -/
theorem two_le_filter_length (p : Candidate → Bool) :
    ∀ (xs : List Candidate) (a b : Candidate),
      a ∈ xs → b ∈ xs → a ≠ b → p a = true → p b = true → 2 ≤ (xs.filter p).length := by
  intro xs
  induction xs with
  | nil => intro a b ha; cases ha
  | cons x xs ih =>
    intro a b ha hb hne pa pb
    rw [List.filter_cons]
    by_cases hx : p x = true
    · rw [ite_eq_left hx]
      simp only [List.length_cons]
      -- one of a, b differs from x, or both are x (impossible)
      have hrest : 1 ≤ (xs.filter p).length := by
        simp only [List.mem_cons] at ha hb
        by_cases hax : a = x
        · -- b ≠ x, so b ∈ xs
          have hbx : b ≠ x := fun h => hne (hax.trans h.symm)
          have hb' : b ∈ xs := by
            rcases hb with h | h
            · exact absurd h hbx
            · exact h
          have : b ∈ xs.filter p := by simp [hb', pb]
          match hf : xs.filter p with
          | [] => rw [hf] at this; cases this
          | _ :: _ => simp
        · have ha' : a ∈ xs := by
            rcases ha with h | h
            · exact absurd h hax
            · exact h
          have : a ∈ xs.filter p := by simp [ha', pa]
          match hf : xs.filter p with
          | [] => rw [hf] at this; cases this
          | _ :: _ => simp
      omega
    · rw [ite_eq_right hx]
      have hax : a ≠ x := fun h => hx (h ▸ pa)
      have hbx : b ≠ x := fun h => hx (h ▸ pb)
      simp only [List.mem_cons] at ha hb
      have ha' : a ∈ xs := by
        rcases ha with h | h
        · exact absurd h hax
        · exact h
      have hb' : b ∈ xs := by
        rcases hb with h | h
        · exact absurd h hbx
        · exact h
      exact ih a b ha' hb' hne pa pb

/-- Lines 274-276: if two distinct remaining eligible accounts share a key,
neither is admitted, regardless of stake. -/
theorem shared_key_excluded_all (eligible : List Candidate) (a b : Candidate)
    (ha : a ∈ eligible) (hb : b ∈ eligible) (hne : a ≠ b) (hkey : a.key = b.key) :
    a ∉ excludeSharedKeys eligible ∧ b ∉ excludeSharedKeys eligible := by
  have h2 : 2 ≤ keyUses eligible a.key :=
    two_le_filter_length (fun c => c.key = a.key) eligible a b ha hb hne (by simp) (by simp [hkey])
  constructor
  · intro hm
    have := (mem_excludeSharedKeys eligible a).mp hm
    omega
  · intro hm
    have := (mem_excludeSharedKeys eligible b).mp hm
    rw [← hkey] at this
    omega

/-- Admitted keys are pairwise distinct: two admitted accounts never share a key. -/
theorem admitted_keys_unique (eligible : List Candidate) (a b : Candidate)
    (ha : a ∈ excludeSharedKeys eligible) (hb : b ∈ excludeSharedKeys eligible)
    (hkey : a.key = b.key) : a = b := by
  by_cases hne : a = b
  · exact hne
  · have ha' := (mem_excludeSharedKeys eligible a).mp ha
    have hb' := (mem_excludeSharedKeys eligible b).mp hb
    have hs := shared_key_excluded_all eligible a b ha'.1 hb'.1 hne hkey
    exact absurd ha hs.1

/-- An account whose key no other remaining eligible account registers is admitted. -/
theorem unique_key_admitted (eligible : List Candidate) (a : Candidate)
    (ha : a ∈ eligible) (h : keyUses eligible a.key = 1) :
    a ∈ excludeSharedKeys eligible :=
  (mem_excludeSharedKeys eligible a).mpr ⟨ha, h⟩

/-- Filtering never adds accounts, so admission is a subset of the eligible input. -/
theorem admitted_subset (eligible : List Candidate) (a : Candidate)
    (h : a ∈ excludeSharedKeys eligible) : a ∈ eligible :=
  ((mem_excludeSharedKeys eligible a).mp h).1

/-! ## Signature attribution (lines 506-510) -/

/-- A signature is accepted for an admitted account when the account's recorded key
equals the key that verifies it. `M` does not name the vote account (lines 347-350),
so the key is the only link. -/
def acceptsSignature (keyOf : Bytes → Bytes) (signingKey account : Bytes) : Bool :=
  keyOf account = signingKey

/-- Lines 508-510: when admitted keys are pairwise distinct, one signature (one
verifying key) is accepted for at most one admitted account. The hypothesis is
exactly the conclusion of `admitted_keys_unique`. -/
theorem unique_keys_one_signature_one_account
    (admitted : List Candidate) (keyOf : Bytes → Bytes)
    (hrec : ∀ c ∈ admitted, keyOf c.account = c.key)
    (huniq : ∀ a ∈ admitted, ∀ b ∈ admitted, a.key = b.key → a.account = b.account)
    (signingKey x y : Bytes)
    (hx : x ∈ admitted.map (·.account)) (hy : y ∈ admitted.map (·.account))
    (ax : acceptsSignature keyOf signingKey x = true)
    (ay : acceptsSignature keyOf signingKey y = true) : x = y := by
  obtain ⟨cx, hcx, hxeq⟩ := List.mem_map.mp hx
  obtain ⟨cy, hcy, hyeq⟩ := List.mem_map.mp hy
  subst hxeq
  subst hyeq
  have ax' : keyOf cx.account = signingKey := of_decide_eq_true ax
  have ay' : keyOf cy.account = signingKey := of_decide_eq_true ay
  apply huniq cx hcx cy hcy
  rw [← hrec cx hcx, ← hrec cy hcy, ax', ay']

/-! ## Activation delay (lines 280-289) -/

/-- If the VAT key requirement activates at the start of epoch `e`, voting begins no
earlier than the start of `e + 2`. -/
def earliestVotingEpoch (vatActivation : Nat) : Nat := vatActivation + 2

/-- The admitted set for epoch `k` is built at the boundary into epoch `k - 1`
(lines 266-267), so it is built under the key requirement iff `k - 1 ≥ e`, i.e. `k ≥ e + 1`. -/
def builtUnderKeyRequirement (vatActivation k : Nat) : Bool := vatActivation + 1 ≤ k

/-- A proof for a block in epoch `k` uses the admitted sets for `k` and `k + 1`
(lines 365-366). Both were built under the key requirement when `k ≥ e + 2`. -/
theorem activation_delay_covers_both_records (e k : Nat) (h : earliestVotingEpoch e ≤ k) :
    builtUnderKeyRequirement e k = true ∧ builtUnderKeyRequirement e (k + 1) = true := by
  simp only [earliestVotingEpoch] at h
  constructor
  · exact decide_eq_true (show e + 1 ≤ k by omega)
  · exact decide_eq_true (show e + 1 ≤ k + 1 by omega)

/-- The epoch just before the delay, `e + 1`, uses the set for `e + 1`, which was built
at the boundary into `e`... and the set for `e`, built before activation. So at least
one of its two records predates the requirement. -/
theorem epoch_before_delay_uses_unchecked_record (e : Nat) :
    builtUnderKeyRequirement e e = false := by
  simp [builtUnderKeyRequirement]

end Simd0772Lean
