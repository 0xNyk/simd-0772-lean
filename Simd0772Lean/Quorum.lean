/-
  Simd0772Lean.Quorum

  Direct post-quantum proof verification (spec lines 360-380).

  `S` is the set of distinct vote account addresses admitted in both `E` and
  `E + 1` with a valid vote for that slot and block ID (lines 365-366).
  `stake(E, S)` sums the weights of `S` in `E`; `total(E)` is all admitted
  stake in `E` (lines 368-370). The proof needs
  `5 * stake(E, S) ≥ 3 * total(E)` and `5 * stake(E + 1, S) ≥ 3 * total(E + 1)`.

  Two checks are added by `0xNyk/simd-0772-verifier` v0.2.0 and are not written
  in the spec: nonzero totals (`ZeroTotalStake`) and slot-in-epoch
  (`SlotOutsideEpoch`). They are separate predicates here, so the spec rule and
  the implementation rule can be compared.

  Signature validity is an abstract Boolean input. ML-DSA-44 itself is not modelled.
-/
import Simd0772Lean.Bytes

namespace Simd0772Lean

/-- One admitted vote account in one epoch record. -/
structure Entry where
  account : Nat
  stake : Nat
  deriving Repr, DecidableEq

abbrev Record := List Entry

def accounts (r : Record) : List Nat := r.map (·.account)

def stakeOf (r : Record) (a : Nat) : Nat :=
  match r.find? (fun e => e.account = a) with
  | some e => e.stake
  | none => 0

def admitted (r : Record) (a : Nat) : Bool := (accounts r).contains a

def totalStake (r : Record) : Nat := (r.map (·.stake)).foldl (· + ·) 0

/-- Sum of `E`-weights over a list of accounts. -/
def stakeSum (r : Record) (xs : List Nat) : Nat := (xs.map (stakeOf r)).foldl (· + ·) 0

/-- A submitted vote, with signature validity already decided by the caller. -/
structure VoteIn where
  account : Nat
  slot : Nat
  block : Nat
  valid : Bool
  deriving Repr, DecidableEq

/-- Distinct vote accounts admitted in both records with a valid vote for `(slot, block)`. -/
def memNat (a : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => match decide (a = x) with
    | true => true
    | false => memNat a xs

theorem memNat_iff (a : Nat) : ∀ xs : List Nat, memNat a xs = true ↔ a ∈ xs
  | [] => by simp [memNat]
  | x :: xs => by
    cases h : decide (a = x) with
    | true =>
      have eq : a = x := of_decide_eq_true h
      have step : memNat a (x :: xs) = true := by
        show (match decide (a = x) with | true => true | false => memNat a xs) = true
        rw [h]
      rw [step]
      constructor
      · intro _; exact eq ▸ List.mem_cons_self
      · intro _; rfl
    | false =>
      have ne : ¬ a = x := of_decide_eq_false h
      have step : memNat a (x :: xs) = memNat a xs := by
        show (match decide (a = x) with | true => true | false => memNat a xs) = memNat a xs
        rw [h]
      rw [step, memNat_iff a xs]
      constructor
      · intro hm; exact List.mem_cons_of_mem _ hm
      · intro hm
        rcases List.mem_cons.mp hm with eq | hm
        · exact False.elim (ne eq)
        · exact hm

/-- Drop later duplicates, keeping the first occurrence. -/
def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => match memNat x xs with
    | true => dedupNat xs
    | false => x :: dedupNat xs

theorem mem_dedupNat (a : Nat) (xs : List Nat) : a ∈ dedupNat xs ↔ a ∈ xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : memNat x xs with
    | true =>
      have step : dedupNat (x :: xs) = dedupNat xs := by
        show (match memNat x xs with | true => dedupNat xs | false => x :: dedupNat xs) = dedupNat xs
        rw [h]
      rw [step, ih]
      constructor
      · intro ha; exact List.mem_cons_of_mem _ ha
      · intro ha
        rcases List.mem_cons.mp ha with heq | ha
        · subst heq
          exact (memNat_iff a xs).mp h
        · exact ha
    | false =>
      have step : dedupNat (x :: xs) = x :: dedupNat xs := by
        show (match memNat x xs with | true => dedupNat xs | false => x :: dedupNat xs) = x :: dedupNat xs
        rw [h]
      rw [step]
      constructor
      · intro ha
        rcases List.mem_cons.mp ha with heq | ha
        · exact heq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mp ha)
      · intro ha
        rcases List.mem_cons.mp ha with heq | ha
        · exact heq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.mpr ha)

def signerSet (rE rE1 : Record) (slot block : Nat) (votes : List VoteIn) : List Nat :=
  dedupNat ((votes.filter fun v => v.slot = slot && v.block = block && v.valid &&
      admitted rE v.account && admitted rE1 v.account).map (·.account))

theorem mem_signerSet (rE rE1 : Record) (slot block : Nat) (votes : List VoteIn) (a : Nat) :
    a ∈ signerSet rE rE1 slot block votes ↔
      ∃ v ∈ votes, v.account = a ∧ v.slot = slot ∧ v.block = block ∧ v.valid = true ∧
        admitted rE a = true ∧ admitted rE1 a = true := by
  simp only [signerSet, mem_dedupNat, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨v, ⟨hv, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩, rfl⟩
    exact ⟨v, hv, rfl, h1, h2, h3, h4, h5⟩
  · rintro ⟨v, hv, rfl, h1, h2, h3, h4, h5⟩
    exact ⟨v, ⟨hv, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩, rfl⟩

/-- Counted signers are admitted in both `E` and `E + 1` (line 365). This is the
intersection condition that the draft-`2d40958` model did not require. -/
theorem intersection_signers_admitted_both (rE rE1 : Record) (slot block : Nat)
    (votes : List VoteIn) (a : Nat) (h : a ∈ signerSet rE rE1 slot block votes) :
    admitted rE a = true ∧ admitted rE1 a = true := by
  obtain ⟨_, _, _, _, _, _, h4, h5⟩ := (mem_signerSet rE rE1 slot block votes a).mp h
  exact ⟨h4, h5⟩

theorem mem_eraseDups_iff (a : Nat) (xs : List Nat) : a ∈ dedupNat xs ↔ a ∈ xs :=
  mem_dedupNat a xs

/-- The spec rule (lines 373-374), with no nonzero-total guard. -/
def specQuorum (rE rE1 : Record) (S : List Nat) : Bool :=
  decide (3 * totalStake rE ≤ 5 * stakeSum rE S) &&
  decide (3 * totalStake rE1 ≤ 5 * stakeSum rE1 S)

/-- The Rust v0.2.0 rule: spec inequalities plus nonzero totals in both records. -/
def guardedQuorum (rE rE1 : Record) (S : List Nat) : Bool :=
  decide (totalStake rE ≠ 0) && decide (totalStake rE1 ≠ 0) && specQuorum rE rE1 S

inductive ProofError where
  | nextEpochNotAdjacent (epoch next : Nat)
  | slotOutsideEpoch (slot epoch : Nat)
  | zeroTotalStake (epoch : Nat)
  | inconsistentVoteTarget
  | insufficientCurrent (signed total : Nat)
  | insufficientNext (signed total : Nat)
  deriving Repr, DecidableEq

structure EpochInfo where
  epoch : Nat
  start : Nat
  stop : Nat
  record : Record
  deriving Repr, DecidableEq

/-- Direct-proof check in the order of Rust v0.2.0, except that the vote-target
check is performed before signer counting, as in Rust. `guardZero` selects the
implementation's nonzero-total guard; `bindSlot` selects the slot-in-epoch check. -/
def verifyDirectProof (guardZero bindSlot : Bool) (e e1 : EpochInfo) (slot block : Nat)
    (votes : List VoteIn) : Except ProofError (List Nat) :=
  if e1.epoch ≠ e.epoch + 1 then .error (.nextEpochNotAdjacent e.epoch e1.epoch)
  else if bindSlot && !(e.start ≤ slot && slot < e.stop) then .error (.slotOutsideEpoch slot e.epoch)
  else if guardZero && totalStake e.record = 0 then .error (.zeroTotalStake e.epoch)
  else if guardZero && totalStake e1.record = 0 then .error (.zeroTotalStake e1.epoch)
  else if votes.any (fun v => v.slot ≠ slot || v.block ≠ block) then .error .inconsistentVoteTarget
  else
    let S := signerSet e.record e1.record slot block votes
    if 5 * stakeSum e.record S < 3 * totalStake e.record then
      .error (.insufficientCurrent (stakeSum e.record S) (totalStake e.record))
    else if 5 * stakeSum e1.record S < 3 * totalStake e1.record then
      .error (.insufficientNext (stakeSum e1.record S) (totalStake e1.record))
    else .ok S

/-! ## Zero total stake -/

theorem foldl_add_zero : ∀ (xs : List Nat), xs.foldl (· + ·) 0 = 0 → ∀ x ∈ xs, x = 0 := by
  intro xs
  induction xs with
  | nil => intro _ x hx; cases hx
  | cons y ys ih =>
    intro h x hx
    -- foldl from 0 equals foldl from y
    have hshift : ∀ (zs : List Nat) (acc : Nat), zs.foldl (· + ·) acc = acc + zs.foldl (· + ·) 0 := by
      intro zs
      induction zs with
      | nil => intro acc; simp
      | cons z zs ihz =>
        intro acc
        simp only [List.foldl_cons]
        rw [ihz (acc + z), ihz (0 + z)]
        omega
    simp only [List.foldl_cons] at h
    rw [hshift] at h
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have : ys.foldl (· + ·) 0 = 0 := by omega
      exact ih this x hx

/-- Without a nonzero-total guard, an empty signer set satisfies both spec
inequalities when both records have total stake 0: `5 * 0 ≥ 3 * 0`. -/
theorem zero_total_vacuous (rE rE1 : Record)
    (hE : totalStake rE = 0) (hE1 : totalStake rE1 = 0) :
    specQuorum rE rE1 [] = true ∧ guardedQuorum rE rE1 [] = false := by
  simp [specQuorum, guardedQuorum, stakeSum, hE, hE1]

/-- The guarded rule never accepts when either total is zero. -/
theorem guarded_rejects_zero (rE rE1 : Record) (S : List Nat)
    (h : totalStake rE = 0 ∨ totalStake rE1 = 0) :
    guardedQuorum rE rE1 S = false := by
  rcases h with h | h <;> simp [guardedQuorum, h]

/-! ## Overlap arithmetic -/

def indicator (p : Nat → Bool) (a : Nat) : Nat := if p a then 1 else 0

theorem indicator_eq (p : Nat → Bool) (a : Nat) : indicator p a = if p a then 1 else 0 := rfl

theorem stakeOf_nonneg (r : Record) (a : Nat) : 0 ≤ stakeOf r a := Nat.zero_le _

/-- Inclusion-exclusion for weighted indicators, summed over a list of accounts. -/
theorem weighted_inclusion_exclusion (w : Nat → Nat) (A B : Nat → Bool) :
    ∀ U : List Nat,
      ((U.map fun a => w a * indicator A a).foldl (· + ·) 0) +
      ((U.map fun a => w a * indicator B a).foldl (· + ·) 0) =
      ((U.map fun a => w a * indicator (fun x => A x || B x) a).foldl (· + ·) 0) +
      ((U.map fun a => w a * indicator (fun x => A x && B x) a).foldl (· + ·) 0) := by
  intro U
  induction U with
  | nil => simp
  | cons a U ih =>
    simp only [List.map_cons, List.foldl_cons]
    -- reduce to ih plus pointwise identity
    have shift : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons z zs ihz =>
        intro acc
        simp only [List.foldl_cons]
        rw [ihz (acc + z), ihz (0 + z)]
        omega
    rw [shift (U.map fun a => w a * indicator A a),
      shift (U.map fun a => w a * indicator B a),
      shift (U.map fun a => w a * indicator (fun x => A x || B x) a),
      shift (U.map fun a => w a * indicator (fun x => A x && B x) a)]
    have pt : w a * indicator A a + w a * indicator B a =
        w a * indicator (fun x => A x || B x) a + w a * indicator (fun x => A x && B x) a := by
      simp only [indicator]
      by_cases hA : A a = true <;> by_cases hB : B a = true <;> simp [hA, hB]
    omega

theorem foldl_add_shift : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons z zs ihz =>
    intro acc
    simp only [List.foldl_cons]
    rw [ihz (acc + z), ihz (0 + z)]
    omega

/-- Stake of the accounts in record `r` that satisfy `p`. The record is the universe. -/
def predStake (r : Record) (p : Nat → Bool) : Nat :=
  ((r.map fun e => e.stake * indicator p e.account).foldl (· + ·) 0)

theorem predStake_le_total (r : Record) (p : Nat → Bool) : predStake r p ≤ totalStake r := by
  unfold predStake totalStake
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.foldl_cons]
    have shift : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons z zs ihz =>
        intro acc
        simp only [List.foldl_cons]
        rw [ihz (acc + z), ihz (0 + z)]
        omega
    rw [foldl_add_shift (r.map fun e => e.stake * indicator p e.account),
      foldl_add_shift (r.map fun e => e.stake)]
    simp only [indicator] at ih ⊢
    split <;> omega

theorem predStake_mono (r : Record) (p q : Nat → Bool) (h : ∀ a, p a = true → q a = true) :
    predStake r p ≤ predStake r q := by
  unfold predStake
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.foldl_cons]
    have shift : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons z zs ihz =>
        intro acc
        simp only [List.foldl_cons]
        rw [ihz (acc + z), ihz (0 + z)]
        omega
    rw [foldl_add_shift (r.map fun e => e.stake * indicator p e.account),
      foldl_add_shift (r.map fun e => e.stake * indicator q e.account)]
    simp only [indicator] at ih ⊢
    by_cases hp : p e.account = true
    · have hq := h _ hp
      simp [hp, hq]
      omega
    · simp [hp]
      omega

theorem predStake_inclusion : ∀ (r : Record) (A B : Nat → Bool),
    predStake r A + predStake r B =
      predStake r (fun x => A x || B x) + predStake r (fun x => A x && B x) := by
  intro r
  induction r with
  | nil => intro A B; simp [predStake]
  | cons e r ih =>
    intro A B
    have ih' := ih A B
    unfold predStake at ih' ⊢
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_add_shift (r.map fun e => e.stake * indicator A e.account),
      foldl_add_shift (r.map fun e => e.stake * indicator B e.account),
      foldl_add_shift (r.map fun e => e.stake * indicator (fun x => A x || B x) e.account),
      foldl_add_shift (r.map fun e => e.stake * indicator (fun x => A x && B x) e.account)]
    have pt : e.stake * indicator A e.account + e.stake * indicator B e.account =
        e.stake * indicator (fun x => A x || B x) e.account +
        e.stake * indicator (fun x => A x && B x) e.account := by
      simp only [indicator]
      by_cases hA' : A e.account = true <;> by_cases hB' : B e.account = true <;> simp [hA', hB']
    omega

/-- Two sets that each hold at least 60% of a record overlap in at least 20%:
`total ≤ 5 * intersection`. Integer form of `60 + 60 - 100 = 20` (line 421). -/
theorem quorum_intersection_ge_20 (r : Record) (A B : Nat → Bool)
    (hA : 3 * totalStake r ≤ 5 * predStake r A)
    (hB : 3 * totalStake r ≤ 5 * predStake r B) :
    totalStake r ≤ 5 * predStake r (fun x => A x && B x) := by
  have hie := weighted_inclusion_exclusion (fun a => a) A B (r.map fun e => e.account)
  -- relate predStake to weighted sums over accounts
  have hrel : ∀ p : Nat → Bool,
      predStake r p = ((r.map fun e => e.stake * indicator p e.account).foldl (· + ·) 0) := fun _ => rfl
  have hunion := predStake_le_total r (fun x => A x || B x)
  have hie' :
      predStake r A + predStake r B =
        predStake r (fun x => A x || B x) + predStake r (fun x => A x && B x) :=
    predStake_inclusion r A B
  have hunion := predStake_le_total r (fun x => A x || B x)
  omega

/-- If every record entry in `I` is Byzantine, the intersection stake is at most the
Byzantine stake. -/
theorem predStake_le_of_subset_on_record (r : Record) (I Z : Nat → Bool)
    (h : ∀ e ∈ r, I e.account = true → Z e.account = true) :
    predStake r I ≤ predStake r Z := by
  unfold predStake
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.foldl_cons]
    have shift : ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons z zs ihz =>
        intro acc
        simp only [List.foldl_cons]
        rw [ihz (acc + z), ihz (0 + z)]
        omega
    rw [foldl_add_shift (r.map fun e => e.stake * indicator I e.account),
      foldl_add_shift (r.map fun e => e.stake * indicator Z e.account)]
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    unfold predStake at ih'
    simp only [indicator] at ih' ⊢
    by_cases hI : I e.account = true
    · have hZ := h e (by simp) hI
      simp [hI, hZ]
      omega
    · simp [hI]
      omega

/-- If the Byzantine stake of a record is strictly less than 20% of that record,
and `I` holds at least 20%, then some record entry is in `I` and is not Byzantine
for that record. The Byzantine predicate is per record (lines 411-414). -/
theorem honest_overlap_of_byz_lt_20 (r : Record) (I Z : Nat → Bool)
    (hI : totalStake r ≤ 5 * predStake r I)
    (hZ : 5 * predStake r Z < totalStake r) :
    ∃ e ∈ r, I e.account = true ∧ Z e.account = false := by
  by_cases hex : ∃ e ∈ r, I e.account = true ∧ Z e.account = false
  · exact hex
  · have hsub : ∀ e ∈ r, I e.account = true → Z e.account = true := by
      intro e he hI'
      by_cases hz : Z e.account = true
      · exact hz
      · exact False.elim (hex ⟨e, he, hI', by simp [hz]⟩)
    have hle := predStake_le_of_subset_on_record r I Z hsub
    omega

/-- At exactly 20% Byzantine stake the overlap can be entirely Byzantine.
Record stakes 4 and 1, total 5. Byzantine is the stake-1 account.
`I` is that same account: `5 * 1 = 5`, so `I` meets the 20% overlap bound,
yet every member of `I` is Byzantine. -/
def exact20Record : Record := [⟨0, 4⟩, ⟨1, 1⟩]

theorem exactly_20_not_sufficient :
    totalStake exact20Record = 5 ∧
    5 * predStake exact20Record (fun a => a = 1) = totalStake exact20Record ∧
    totalStake exact20Record ≤ 5 * predStake exact20Record (fun a => a = 1) ∧
    ¬ ∃ e ∈ exact20Record, (e.account = 1) = true ∧ (e.account = 1) = false := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨e, _, h1, h2⟩
  simp at h1 h2
  omega

end Simd0772Lean
