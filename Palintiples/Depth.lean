import Std

/-!
A local obstruction to long runs of matching outer carry pairs.
All indices are zero-based, starting at the units digit.
-/

namespace Palintiples

/-- Eliminate the opposite digit from two matched columns. -/
private theorem matchedColumn {n b x y z d e : Nat} (hn : 1 < n)
    (h : n * e + x = d + b * y) (h' : n * d + x = e + b * z) :
    (n + 1) * ((n - 1) * d + x) = b * (n * z + y) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [Nat.succ_sub_one]
    grind

/-- Clearing the reduced denominator retains the divisibility information. -/
private theorem reducedColumn {n b u v d₀ d a x y z : Nat}
    (hrat : b * u = (n + 1) * v * d₀) (hfrac : a * v = (n - 1) * u)
    (hcol : (n + 1) * ((n - 1) * d + x) = b * (n * z + y)) :
    u * x + v * (a * d) = v * (d₀ * (n * z + y)) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n + 1 by omega)
  grind

/-- Each inward column of known symmetry contributes one further factor
    of the reduced denominator to the carries nearer the outside. -/
private theorem stripDivisibility {n u v L : Nat} {d c : Nat → Nat}
    (hc : c 0 = 0) (huv : Nat.Coprime u v)
    (heq : ∀ i, 1 ≤ i → i ≤ L →
      u * c i + v * (c 1 * d i) = v * (d 0 * (n * c (i - 1) + c (i + 1)))) :
    ∀ r i, i + r ≤ L + 1 → v ^ r ∣ c i := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    intro i hi
    by_cases hz : i = 0
    · simp [hz, hc]
    have left : v ^ r ∣ c (i - 1) := ih _ (by omega)
    have right : v ^ r ∣ c (i + 1) := ih _ (by omega)
    have initial : v ^ r ∣ c 1 := ih _ (by omega)
    apply (huv.symm.pow_left (r + 1)).dvd_of_dvd_mul_left
    rw [Nat.pow_succ']
    have hterm : v * v ^ r ∣ v * (c 1 * d i) :=
      Nat.mul_dvd_mul_left v (Nat.dvd_trans initial (Nat.dvd_mul_right _ _))
    apply (Nat.dvd_add_left hterm).mp
    rw [heq i (by omega) (by omega)]
    apply Nat.mul_dvd_mul_left
    exact Nat.dvd_trans (Nat.dvd_add (Nat.dvd_trans left (Nat.dvd_mul_left _ n)) right)
      (Nat.dvd_mul_left _ _)

/-- If the first `L + 1` pairs of carries match but `n + 1` does not divide
    the base, the denominator `v` of the reduced fraction `c 1 / (n - 1)`
    is at least three and its `(L + 1)`-st power divides `n - 1`. -/
theorem depth {n b k L : Nat} {d c : Nat → Nat}
    (hn : 1 < n) (hb : n < b) (h0 : 0 < d 0) (hc : c 0 = 0) (he : c (k + 1) = 0)
    (hbound : ∀ i, i ≤ k + 1 → c i < n)
    (hr : ∀ i, i ≤ k → n * d (k - i) + c i = d i + b * c (i + 1))
    (hL : L ≤ k) (hs : ∀ i, i ≤ L → c (k - i) = c i)
    (hbad : ¬ (n + 1) ∣ b) :
    ∃ u v : Nat, 2 ≤ u ∧ u < v ∧ Nat.Coprime u v ∧ c 1 * v = (n - 1) * u ∧
      v ^ (L + 1) ∣ n - 1 ∧ 3 ^ (L + 1) ≤ n - 1 := by
  have matched (i : Nat) (hi : i ≤ L) :
      (n + 1) * ((n - 1) * d i + c i) = b * (n * c (k - i + 1) + c (i + 1)) := by
    have rev := hr (k - i) (by omega)
    rw [show k - (k - i) = i by omega, hs i hi] at rev
    exact matchedColumn hn (hr i (by omega)) rev
  have outer : (n + 1) * ((n - 1) * d 0) = b * c 1 := by
    simpa only [Nat.sub_zero, hc, he, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      matched 0 (Nat.zero_le _)
  have hm : 0 < n - 1 := by omega
  have ha : 0 < c 1 := by
    have hp := Nat.mul_pos (show 0 < n + 1 by omega) (Nat.mul_pos hm h0)
    apply (Nat.mul_lt_mul_left (Nat.lt_trans (Nat.zero_lt_of_lt hn) hb)).mp
    rw [Nat.mul_zero, ← outer]
    exact hp
  let g := Nat.gcd (c 1) (n - 1)
  let u := c 1 / g
  let v := (n - 1) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have gu : g * u = c 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gv : g * v = n - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have frac : c 1 * v = (n - 1) * u := by
    rw [← gu, ← gv]
    ac_rfl
  have rat : b * u = (n + 1) * v * d 0 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = b * (g * u) := by ac_rfl
      _ = (n + 1) * ((g * v) * d 0) := by rw [gu, gv, outer]
      _ = _ := by ac_rfl
  have hu : 2 ≤ u := by
    apply Nat.le_of_not_lt
    intro h
    have h1 : u = 1 := by
      have up : 0 < u := Nat.pos_of_mul_pos_left (show 0 < g * u from gu.symm ▸ ha)
      omega
    rw [h1, Nat.mul_one, Nat.mul_assoc] at rat
    exact hbad ⟨_, rat⟩
  have huv : u < v := by
    have hle : u ≤ v := by
      apply Nat.le_of_mul_le_mul_left _ hg
      rw [gu, gv]
      have := hbound 1 (by omega)
      omega
    apply Nat.lt_of_not_ge
    intro h
    have eq : u = v := by omega
    have eq1 : c 1 = n - 1 := by rw [← gu, eq, gv]
    apply hbad
    refine ⟨d 0, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hm
    rw [eq1] at outer
    rw [← outer]
    ac_rfl
  have eq (i : Nat) (hi : 1 ≤ i) (h : i ≤ L) :
      u * c i + v * (c 1 * d i) = v * (d 0 * (n * c (i - 1) + c (i + 1))) := by
    have hcol := matched i h
    rw [show k - i + 1 = k - (i - 1) by omega, hs _ (by omega)] at hcol
    exact reducedColumn rat frac hcol
  have hd : v ^ L ∣ c 1 := stripDivisibility hc cop eq L 1 (by omega)
  have hd' : v ^ (L + 1) ∣ n - 1 := by
    apply (cop.symm.pow_left (L + 1)).dvd_of_dvd_mul_right
    rw [← frac, Nat.pow_succ]
    exact Nat.mul_dvd_mul_right hd v
  exact ⟨u, v, hu, huv, cop, frac, hd',
    Nat.le_trans (Nat.pow_le_pow_left (by omega : 3 ≤ v) _) (Nat.le_of_dvd hm hd')⟩

end Palintiples
