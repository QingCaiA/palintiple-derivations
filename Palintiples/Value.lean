import Std

namespace Palintiples

/-- Base-`b` value of the first `len` digits, with the units digit at index zero. -/
def value (b : Nat) (f : Nat → Nat) (len : Nat) : Nat :=
  match len with
  | 0 => 0
  | j + 1 => f 0 + b * value b (fun i => f (i + 1)) j

/-- The carry entering column `j` in the multiplication of `x` by `n`. -/
def carry (n b : Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => (n * x j + carry n b x j) / b

/- Passing an arbitrary incoming carry to the shorter word makes induction
   possible without changing the requirement of zero final overflow. -/
private theorem columns_aux {n b : Nat} (hb : 0 < b) (len t : Nat)
    (x d : Nat → Nat) (digits : ∀ i, i < len → x i < b ∧ d i < b) :
    value b d len = n * value b x len + t ↔
      ∃ c : Nat → Nat, c 0 = t ∧ c len = 0 ∧
        ∀ i, i < len → n * x i + c i = d i + b * c (i + 1) := by
  induction len generalizing t x d with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => 0, by simpa [value] using h, rfl, fun i hi => by omega⟩
    · rintro ⟨c, hc, hlast, _⟩
      simp [value, ← hc, hlast]
  | succ j ih =>
    let X := fun i => x (i + 1)
    let D := fun i => d (i + 1)
    have tail : ∀ i, i < j → X i < b ∧ D i < b :=
      fun i hi => digits (i + 1) (Nat.succ_lt_succ hi)
    have h0 := (digits 0 (Nat.zero_lt_succ j)).2
    change d 0 + b * value b D j = n * (x 0 + b * value b X j) + t ↔ _
    rw [Nat.mul_add, Nat.mul_left_comm n b, Nat.add_right_comm _ _ t]
    constructor
    · intro h
      let q := (n * x 0 + t) / b
      have hq : value b D j = n * value b X j + q := by
        have he := congrArg (fun v : Nat => v / b) h
        simpa only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0,
          Nat.zero_add, q, Nat.add_comm] using he
      have hr : n * x 0 + t = d 0 + b * q := by
        have he := congrArg (fun v : Nat => v % b) h
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0] at he
        rw [he]
        exact (Nat.mod_add_div _ _).symm
      obtain ⟨c, hc, hlast, hs⟩ := (ih q X D tail).mp hq
      refine ⟨fun i => match i with | 0 => t | u + 1 => c u, rfl, hlast, ?_⟩
      intro i hi
      cases i with
      | zero => exact hr.trans (by rw [← hc])
      | succ u => exact hs u (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨c, hc, hlast, hs⟩
      have hq : value b D j = n * value b X j + c 1 :=
        (ih (c 1) X D tail).mpr
          ⟨fun i => c (i + 1), rfl, hlast, fun i hi => hs (i + 1) (Nat.succ_lt_succ hi)⟩
      rw [hq, ← hc, hs 0 (Nat.zero_lt_succ j), Nat.mul_add]
      ac_rfl

/-- The ordinary multiplication equation is equivalent to column equations
    with the incoming carry and the final overflow both zero. -/
theorem value_iff_columns {n b k : Nat} {x d : Nat → Nat}
    (hn : 1 < n) (hb : n < b) (hx : ∀ i, i ≤ k → x i < b)
    (hd : ∀ i, i ≤ k → d i < b) :
    value b d (k + 1) = n * value b x (k + 1) ↔
      ∃ c : Nat → Nat, c 0 = 0 ∧ c (k + 1) = 0 ∧
        ∀ i, i ≤ k → n * x i + c i = d i + b * c (i + 1) := by
  simpa only [Nat.add_zero, Nat.lt_succ_iff] using
    (columns_aux (n := n) (b := b) (by omega) (k + 1) 0 x d
      (fun i hi => ⟨hx i (Nat.le_of_lt_succ hi), hd i (Nat.le_of_lt_succ hi)⟩))

/-- On the represented columns any solution has exactly the usual carries. -/
theorem carry_eq {n b k : Nat} {x d c : Nat → Nat}
    (hb : 0 < b) (hd : ∀ i, i ≤ k → d i < b) (h0 : c 0 = 0)
    (hr : ∀ i, i ≤ k → n * x i + c i = d i + b * c (i + 1)) :
    ∀ i, i ≤ k + 1 → c i = carry n b x i := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have h : j ≤ k := by omega
    rw [carry, ← ih (by omega), hr j h, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (hd j h), Nat.zero_add]

end Palintiples
