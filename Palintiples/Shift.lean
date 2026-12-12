import Palintiples.Core

/-!
The shifted-symmetry criterion of B. V. Holt, arXiv:1410.2356v2,
Theorem 4. The carries here include both boundary zeroes.
-/

namespace Palintiples

def Shifted (k : Nat) (c : Nat → Nat) : Prop :=
  ∀ i, i ≤ k + 1 → c (k + 1 - i) = c i

namespace Columns

variable {n b k : Nat} {d c : Nat → Nat} (P : Columns n b k (rev k) d c)

include P

/-- Eliminate the opposite digit, assuming only the preceding matched pair. -/
private theorem nextShift (i : Nat) (hi : i ≤ k)
    (h : c (k + 1 - i) = c i) :
    c (k - i) + (n + 1) * (n - 1) * d (k - i) =
      c (i + 1) + ((n + 1) * (n - 1) * c (i + 1) +
        (b - n) * (c i + n * c (i + 1))) := by
  have e := P.pair (k - i) (by omega)
  unfold rev at e
  rw [show k - (k - i) = i by omega, show k - i + 1 = k + 1 - i by omega, h] at e
  have mn := Nat.sub_add_cancel (Nat.le_of_lt P.hn)
  have bn := Nat.sub_add_cancel (Nat.le_of_lt P.hb)
  grind

theorem shift_dvd (h : Shifted k c) :
    ∀ i, i ≤ k → (n + 1) * (n - 1) ∣ (b - n) * c i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [P.start, Nat.mul_zero]
    exact Nat.dvd_zero _
  | succ i ih =>
    intro hi
    have e := P.pair i (by omega)
    unfold rev at e
    have h₁ := h (i + 1) (by omega)
    rw [show k + 1 - (i + 1) = k - i by omega] at h₁
    rw [show k - i + 1 = k + 1 - i by omega, h i (by omega), h₁] at e
    have mn := Nat.sub_add_cancel (Nat.le_of_lt P.hn)
    have bn := Nat.sub_add_cancel (Nat.le_of_lt P.hb)
    have col : (n + 1) * (n - 1) * d i = (b - n) * c (i + 1) +
        (n * ((b - n) * c i) + (n + 1) * (n - 1) * c i) := by grind
    have tail := Nat.dvd_add (Nat.dvd_mul_left_of_dvd (ih (by omega)) n)
      (Nat.dvd_mul_right ((n + 1) * (n - 1)) (c i))
    apply (Nat.dvd_add_left tail).mp
    rw [← col]
    exact Nat.dvd_mul_right _ _

/-- The first nonzero carry forces the gcd to be at least n + 1. -/
private theorem largeGcd (h : Shifted k c) :
    n < Nat.gcd ((n + 1) * (n - 1)) (b - n) := by
  have mn : 0 < n - 1 := by have := P.hn; omega
  have e := P.pair 0 (Nat.zero_le _)
  have h₁ := h 1 (by omega)
  simp only [Nat.add_sub_cancel] at h₁
  rw [P.swap, P.stop, P.start, h₁] at e
  simp only [Nat.add_zero, Nat.mul_zero] at e
  have bn := Nat.sub_add_cancel (Nat.le_of_lt P.hb)
  have col : (b - n) * c 1 = (n + 1) * (n - 1) * d 0 := by grind
  let m := (n + 1) * (n - 1)
  have hm : 0 < m := Nat.mul_pos (Nat.succ_pos n) mn
  have h₀ : 0 < c 1 :=
    Nat.pos_of_mul_pos_left (col.symm ▸ Nat.mul_pos hm P.units)
  have hd : m ∣ Nat.gcd m (b - n) * c 1 := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_mul_right _ _) ⟨d 0, col⟩
  apply Nat.le_of_mul_le_mul_right _ mn
  exact Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ hm) h₀) hd)
    (Nat.mul_le_mul_left _ (show c 1 ≤ n - 1 by have := P.bound 1 (by omega); omega))

theorem shifted : Shifted k c ↔ n < Nat.gcd ((n + 1) * (n - 1)) (b - n) := by
  constructor
  · exact P.largeGcd
  intro hg i hi
  induction i with
  | zero => rw [Nat.sub_zero, P.stop, P.start]
  | succ i ih =>
    rw [show k + 1 - (i + 1) = k - i by omega]
    let m := (n + 1) * (n - 1)
    let g := Nat.gcd m (b - n)
    have gm : g ∣ m := Nat.gcd_dvd_left _ _
    have gb : g ∣ b - n := Nat.gcd_dvd_right _ _
    have he := P.nextShift i (by omega) (ih (by omega))
    obtain ⟨r, hr⟩ := Nat.dvd_mul_right_of_dvd gm (d (k - i))
    obtain ⟨s, hs⟩ := Nat.dvd_add (Nat.dvd_mul_right_of_dvd gm (c (i + 1)))
      (Nat.dvd_mul_right_of_dvd gb (c i + n * c (i + 1)))
    have hmod := congrArg (fun a => a % g) he
    change (c (k - i) + m * d (k - i)) % g =
      (c (i + 1) + (m * c (i + 1) + (b - n) * (c i + n * c (i + 1)))) % g at hmod
    rw [hr, hs, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_trans (P.bound (k - i) (by omega)) hg),
      Nat.mod_eq_of_lt (Nat.lt_trans (P.bound (i + 1) hi) hg)] at hmod
    exact hmod

end Columns
end Palintiples
