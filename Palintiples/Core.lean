import Std

/-!
Columns are numbered from the units place. The input to multiplication at i
is d (p i), the output d i. There is one more carry than there are digits.
-/
namespace Palintiples

structure Columns (n b k : Nat) (p d c : Nat → Nat) : Prop where
  hn : 1 < n
  hb : n < b
  swap : p 0 = k
  inv : ∀ i, i ≤ k → p i ≤ k ∧ p (p i) = i
  digits : ∀ i, i ≤ k → d i < b
  units : 0 < d 0
  lead : 0 < d k
  start : c 0 = 0
  stop : c (k+1) = 0
  col : ∀ i, i ≤ k → n * d (p i) + c i = d i + b * c (i+1)

def Aligned (k : Nat) (p c : Nat → Nat) : Prop :=
  ∀ i, i ≤ k → c (p i) = c i

def Binary (n k : Nat) (c : Nat → Nat) : Prop :=
  ∀ i, i ≤ k → c i = 0 ∨ c i = n-1

def rev (k i : Nat) := k - i

theorem rev_inv (k i : Nat) (hi : i ≤ k) : rev k i ≤ k ∧ rev k (rev k i) = i := by
  unfold rev
  omega

/-- The gcd of the seed and the first len entries. -/
def content (m : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => m
  | i+1 => Nat.gcd (content m c i) (c i)

theorem content_iff {a m len : Nat} {c : Nat → Nat} :
    a ∣ content m c len ↔ a ∣ m ∧ ∀ i, i < len → a ∣ c i := by
  induction len with
  | zero => simp [content]
  | succ j ih =>
    rw [content]
    constructor
    · intro h
      obtain ⟨hm, hs⟩ := ih.mp (Nat.dvd_trans h (Nat.gcd_dvd_left _ _))
      refine ⟨hm, fun i hi => ?_⟩
      by_cases e : i = j
      · subst i
        exact Nat.dvd_trans h (Nat.gcd_dvd_right _ _)
      · exact hs i (by omega)
    · rintro ⟨hm, hs⟩
      exact Nat.dvd_gcd (ih.mpr ⟨hm, fun i hi => hs i (by omega)⟩) (hs j (by omega))

theorem content_scale {a r m len : Nat} {c : Nat → Nat}
    (hm : a ∣ r*m) (hc : ∀ i, i < len → a ∣ r*c i) :
    a ∣ r * content m c len := by
  induction len with
  | zero => exact hm
  | succ j ih =>
    rw [content, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (ih fun i hi => hc i (by omega)) (hc j (by omega))

namespace Columns
variable {n b k : Nat} {p d c : Nat → Nat} (P : Columns n b k p d c)

include P

theorem bound : ∀ i, i ≤ k+1 → c i < n := by
  intro i
  induction i with
  | zero => intro _; rw [P.start]; exact Nat.lt_trans Nat.zero_lt_one P.hn
  | succ i ih =>
    intro hi
    have h := P.col i (by omega)
    have e := P.digits _ (P.inv i (by omega)).1
    have w := Nat.mul_le_mul_left n e
    rw [Nat.mul_succ] at w
    have v := ih (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [Nat.mul_comm b n]
    omega

theorem pair (i : Nat) (hi : i ≤ k) :
    (n+1)*(n-1)*d i + c i + n*c (p i) = b*(c (i+1)+n*c (p i+1)) := by
  have h := P.col i hi
  have g := P.col (p i) (P.inv i hi).1
  rw [(P.inv i hi).2] at g
  have v : n-1+1 = n := Nat.sub_add_cancel (Nat.le_of_lt P.hn)
  grind

theorem aligned_of_base (hb : n+1 ∣ b) : Aligned k p c := by
  intro i hi
  obtain ⟨q, hq⟩ := hb
  have e := P.pair i hi
  have eq : c i + (n+1)*((n-1)*d i+c (p i)) =
      c (p i) + (n+1)*(q*(c (i+1)+n*c (p i+1))) := by grind
  have a := P.bound i (by omega)
  have v := P.bound (p i) (Nat.le_succ_of_le (P.inv i hi).1)
  have w := congrArg (fun x => x % (n+1)) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show c i < n+1 by omega),
    Nat.mod_eq_of_lt (show c (p i) < n+1 by omega)] at w
  exact w.symm

theorem first (h : Aligned k p c) :
    (n+1)*(n-1)*d 0 = b*c 1 := by
  have e := P.pair 0 (Nat.zero_le _)
  rw [h 0 (Nat.zero_le _), P.swap, P.stop, P.start] at e
  simpa using e

theorem first_pos (h : Aligned k p c) : 0 < c 1 := by
  have e := P.first h
  have t := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n)
    (show 0 < n-1 by have := P.hn; omega)) P.units
  rw [e] at t
  exact Nat.pos_of_mul_pos_left t

/-- Cancel the content of the entire carry string, including the seed m = n-1. -/
theorem first_max (h : Aligned k p c) : c 1 = n-1 := by
  let g := content (n-1) c (k+2)
  have gd : g ∣ n-1 ∧ ∀ i, i < k+2 → g ∣ c i :=
    content_iff.mp (Nat.dvd_refl _)
  have gp := Nat.pos_of_dvd_of_pos gd.1 (show 0 < n-1 by have := P.hn; omega)
  have step : ∀ i, i < k+2 → (n-1)*g ∣ c 1*c i := by
    intro i hi
    by_cases him : i ≤ k
    · have e := P.pair i him
      rw [h i him] at e
      have f := P.first h
      have z : (n-1)*(c 1*d i) + c 1*c i =
          (n-1)*(d 0*(c (i+1)+n*c (p i+1))) := by
        apply Nat.mul_left_cancel (Nat.succ_pos n)
        calc
          _ = c 1*((n+1)*(n-1)*d i+c i+n*c i) := by grind
          _ = _ := by rw [e]; grind
      apply (Nat.dvd_add_iff_right (Nat.mul_dvd_mul (Nat.dvd_refl (n-1))
        (Nat.dvd_mul_right_of_dvd (gd.2 1 (by omega)) (d i)))).mpr
      rw [z]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_add (gd.2 _ (by omega)) (Nat.dvd_mul_left_of_dvd
          (gd.2 _ (by have := (P.inv i him).1; omega)) _)) _)
    · rw [show i = k+1 by omega, P.stop, Nat.mul_zero]
      exact Nat.dvd_zero _
  have seed : (n-1)*g ∣ c 1*(n-1) := by
    rw [Nat.mul_comm (c 1)]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (gd.2 1 (by omega))
  have key : n-1 ∣ c 1 := Nat.dvd_of_mul_dvd_mul_right gp (content_scale seed step)
  have := Nat.le_of_dvd (P.first_pos h) key
  have := P.bound 1 (by omega)
  omega

theorem base_eq (h : Aligned k p c) : b = (n+1)*d 0 := by
  have f := P.first h
  rw [P.first_max h] at f
  apply Nat.mul_right_cancel (show 0 < n-1 by have := P.hn; omega)
  grind

theorem alignment : Aligned k p c ↔ n+1 ∣ b :=
  ⟨fun h => ⟨d 0, P.base_eq h⟩, P.aligned_of_base⟩

theorem reduced {q : Nat} (hq : b = (n+1)*q) (i : Nat) (hi : i ≤ k) :
    (n-1)*d i + c i = q*(c (i+1)+n*c (p i+1)) := by
  have e := P.pair i hi
  rw [P.aligned_of_base ⟨q, hq⟩ i hi, hq] at e
  apply Nat.mul_left_cancel (Nat.succ_pos n)
  grind

end Columns
end Palintiples
