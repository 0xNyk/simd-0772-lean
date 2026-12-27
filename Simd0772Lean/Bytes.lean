/-
  Simd0772Lean.Bytes

  Byte lists and little-endian codecs used by the SIMD-0772 registration and
  vote wire formats.

  Spec pin: proposals/0772-post-quantum-consensus-safety.md at merge commit
  22a89cbdb526db9f08ec05e5cc3f813ade5e5568 (PR #772, merged Dec 23, 2026).

  Bytes are modelled as `List UInt8`, so every codec lemma is a structural
  statement. Pure Lean 4 core: no Mathlib, no custom axioms, no `sorry`.
-/

namespace Simd0772Lean

abbrev Bytes := List UInt8

/-! ## Primary-source constants -/

/-- FIPS 204 ML-DSA-44 public key length. -/
def mldsa44PkLen : Nat := 1312
/-- FIPS 204 ML-DSA-44 signature length (spec line 309). -/
def mldsa44SigLen : Nat := 2420

/-! ## Little-endian values -/

/-- Little-endian unsigned value of a byte list. -/
def leVal : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leVal bs

/-- `n` encoded as `width` little-endian bytes (truncated if it does not fit). -/
def encLE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => UInt8.ofNat (n % 256) :: encLE w (n / 256)

def encU16LE (n : Nat) : Bytes := encLE 2 n
def encU32LE (n : Nat) : Bytes := encLE 4 n
def encU64LE (n : Nat) : Bytes := encLE 8 n

theorem encLE_length (w n : Nat) : (encLE w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encLE, ih]

/-- Constructive form of `Nat.mod_mul` for base 256.
The library proof of `Nat.mod_mul` goes through `Nat.div_lt_of_lt_mul`,
which depends on `Classical.choice`. This proof does not. -/
theorem mod_mul_256 (x w : Nat) :
    x % (256 * 256 ^ w) = x % 256 + 256 * (x / 256 % 256 ^ w) := by
  have hx : 256 * (x / 256) + x % 256 = x := Nat.div_add_mod x 256
  have hq : 256 ^ w * (x / 256 / 256 ^ w) + x / 256 % 256 ^ w = x / 256 :=
    Nat.div_add_mod (x / 256) (256 ^ w)
  have hr : x / 256 % 256 ^ w < 256 ^ w := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hs : x % 256 < 256 := Nat.mod_lt _ (by decide)
  have hlt : x % 256 + 256 * (x / 256 % 256 ^ w) < 256 * 256 ^ w := by
    have h1 : 256 * (x / 256 % 256 ^ w + 1) ≤ 256 * 256 ^ w :=
      Nat.mul_le_mul_left 256 hr
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hsplit :
      x = (x % 256 + 256 * (x / 256 % 256 ^ w)) + (256 * 256 ^ w) * (x / 256 / 256 ^ w) := by
    have hdist : 256 * (256 ^ w * (x / 256 / 256 ^ w) + x / 256 % 256 ^ w) =
        256 * 256 ^ w * (x / 256 / 256 ^ w) + 256 * (x / 256 % 256 ^ w) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    calc
      x = 256 * (x / 256) + x % 256 := hx.symm
      _ = 256 * (256 ^ w * (x / 256 / 256 ^ w) + x / 256 % 256 ^ w) + x % 256 := by rw [hq]
      _ = (x % 256 + 256 * (x / 256 % 256 ^ w)) + (256 * 256 ^ w) * (x / 256 / 256 ^ w) := by
        rw [hdist]; omega
  calc
    x % (256 * 256 ^ w)
        = ((x % 256 + 256 * (x / 256 % 256 ^ w)) +
            (256 * 256 ^ w) * (x / 256 / 256 ^ w)) % (256 * 256 ^ w) := by rw [← hsplit]
    _ = (x % 256 + 256 * (x / 256 % 256 ^ w)) % (256 * 256 ^ w) :=
        Nat.add_mul_mod_self_left _ _ _
    _ = x % 256 + 256 * (x / 256 % 256 ^ w) := Nat.mod_eq_of_lt hlt

theorem leVal_encLE (w n : Nat) : leVal (encLE w n) = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [encLE, leVal, Nat.mod_one]
  | succ w ih =>
    simp only [encLE, leVal, ih, UInt8.toNat_ofNat']
    have hmod : n % 256 % 256 = n % 256 := Nat.mod_mod_of_dvd n (Nat.dvd_refl 256)
    rw [hmod]
    have hpow : 256 ^ (w + 1) = 256 * 256 ^ w := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, mod_mul_256]

theorem leVal_encLE_of_lt (w n : Nat) (h : n < 256 ^ w) : leVal (encLE w n) = n := by
  rw [leVal_encLE, Nat.mod_eq_of_lt h]

theorem leVal_lt (bs : Bytes) : leVal bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [leVal]
  | cons b bs ih =>
    simp only [leVal, List.length_cons]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hpow : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega

/-- Decoding then encoding recovers any byte list of the given width. -/
theorem encLE_leVal (bs : Bytes) : encLE bs.length (leVal bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, leVal, encLE, List.cons.injEq]
    constructor
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      omega
    · have hb : b.toNat < 256 := UInt8.toNat_lt b
      have : (b.toNat + 256 * leVal bs) / 256 = leVal bs := by omega
      rw [this, ih]

/-! ## Fixed-length reads -/

/-- Split off exactly `n` bytes; `none` if fewer than `n` bytes remain. -/
def takeExact : Nat → Bytes → Option (Bytes × Bytes)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | n + 1, b :: bs =>
    match takeExact n bs with
    | none => none
    | some (xs, rest) => some (b :: xs, rest)

theorem takeExact_append (n : Nat) (xs rest : Bytes) (h : xs.length = n) :
    takeExact n (xs ++ rest) = some (xs, rest) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons b t => cases h
  | succ n ih =>
    cases xs with
    | nil => cases h
    | cons b t =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [takeExact, ih t h]

theorem takeExact_some_length : ∀ {n : Nat} {bs xs rest : Bytes},
    takeExact n bs = some (xs, rest) → xs.length = n ∧ xs ++ rest = bs := by
  intro n
  induction n with
  | zero =>
    intro bs xs rest h
    simp only [takeExact, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro bs xs rest h
    cases bs with
    | nil => simp [takeExact] at h
    | cons b t =>
      simp only [takeExact] at h
      cases ht : takeExact n t with
      | none => simp [ht] at h
      | some p =>
        obtain ⟨ys, r⟩ := p
        simp [ht] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := ih ht
        subst h2
        simp [h1]

/-- `takeExact` fails exactly when fewer than `n` bytes are available. -/
theorem takeExact_none_iff : ∀ (n : Nat) (bs : Bytes),
    takeExact n bs = none ↔ bs.length < n := by
  intro n
  induction n with
  | zero => intro bs; simp [takeExact]
  | succ n ih =>
    intro bs
    cases bs with
    | nil => simp [takeExact]
    | cons b t =>
      simp only [takeExact, List.length_cons]
      cases ht : takeExact n t with
      | none =>
        have hlt := (ih t).mp ht
        simp
        omega
      | some p =>
        obtain ⟨ys, r⟩ := p
        have hlen := (takeExact_some_length ht).1
        have hne : ¬ t.length < n := fun hlt => by
          have := (ih t).mpr hlt
          rw [ht] at this
          cases this
        simp
        omega

end Simd0772Lean
