import Palintiples.Correction
import Palintiples.Examples

namespace Palintiples
variable {n b k : Nat} {d : Nat → Nat}

private theorem pow_odd (r : Nat) : 3^r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; omega

private theorem exponential (r : Nat) (hr : 3 ≤ r) : 2*3^r ≤ 4^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : r = 2
    · subst r; decide
    have := ih (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

/-- A factor of two beyond the bare denominator bound for three or more pairs. -/
theorem stronger_depth (W : Palintiple n b k d) {L : Nat} (hL : L ≤ k)
    (hmin : 2 ≤ L)
    (hs : ∀ i, i ≤ L → carries n b (rev k) d (k-i) = carries n b (rev k) d i)
    (hbad : ¬ Symmetric n b k d) : 2*3^(L+1) ≤ n-1 := by
  obtain ⟨u,v,hu,hv,_,frac,hd,hlo⟩ := local_obstruction W hL hs hbad
  have hm : 0 < n-1 := by have := W.hn; omega
  have hpos := Nat.le_of_dvd hm hd
  by_cases hv4 : 4 ≤ v
  · exact Nat.le_trans (exponential (L+1) (by omega))
      (Nat.le_trans (Nat.pow_le_pow_left hv4 _) hpos)
  rw [show u = 2 by omega,show v = 3 by omega] at frac
  rw [show v = 3 by omega] at hd
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨t,ht⟩ := hd
  have ht2 : t < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(L+1))
    rw [← ht,Nat.mul_comm _ 2]
    exact small
  have he : n-1 = 3^(L+1) := by
    have : t = 1 := by
      by_cases e : t = 0
      · rw [e,Nat.mul_zero] at ht
        omega
      · omega
    rw [ht,this,Nat.mul_one]
  have odd := pow_odd (L+1)
  have hcop : Nat.Coprime (n+1) 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec 2,
      show (n+1)%2 = 1 by omega]
    decide
  have f := W.columns.pair 0 (by omega)
  rw [show carries n b (rev k) d (rev k 0) = carries n b (rev k) d 0 from
      hs 0 (by omega),W.swap,W.columns.stop,W.columns.start] at f
  simp only [Nat.mul_zero,Nat.add_zero] at f
  change (n+1)*(n-1)*d 0 = b*carries n b (rev k) d 1 at f
  have key : b*2 = (n+1)*(3*d 0) := by
    apply Nat.mul_left_cancel hm
    calc
      _ = b*(carries n b (rev k) d 1 * 3) := by rw [frac]; ac_rfl
      _ = _ := by rw [← Nat.mul_assoc,← f]; ac_rfl
  exact hbad ((holt_iff W).mpr (hcop.dvd_of_dvd_mul_right ⟨_,key⟩))

def FourPairs (n : Nat) : Prop :=
  ∃ b k d, Palintiple n b k d ∧ 3 ≤ k ∧
    (∀ i, i ≤ 3 → carries n b (rev k) d (k-i) = carries n b (rev k) d i) ∧
    ¬ Symmetric n b k d

theorem four_pairs_min : FourPairs 163 ∧ ∀ n, FourPairs n → 163 ≤ n := by
  constructor
  · obtain ⟨P,h,fail,_⟩ := depth_example
    refine ⟨4182,11,depthDigits,P.word,by decide,?_,?_⟩
    · intro i hi
      rw [← P.canonical _ (by omega),← P.canonical _ (by omega)]
      exact h i hi
    · intro hs
      apply fail
      rw [P.canonical _ (by decide), P.canonical 4 (by decide)]
      exact hs 4 (by decide)
  · rintro n ⟨b,k,d,W,hk,h,ns⟩
    have := stronger_depth W hk (by decide) h ns
    omega

/-- Fixing n and b fixes both symmetry predicates, even across lengths. -/
theorem same_type {l : Nat} {e : Nat → Nat}
    (W : Palintiple n b k d) (V : Palintiple n b l e) :
    (Symmetric n b k d ↔ Symmetric n b l e) ∧
    (Shifted k (carries n b (rev k) d) ↔ Shifted l (carries n b (rev l) e)) :=
  ⟨(holt_iff W).trans (holt_iff V).symm, W.columns.shifted.trans V.columns.shifted.symm⟩

theorem disjoint (W : Palintiple n b k d) (hs : Symmetric n b k d) :
    ¬ Shifted k (carries n b (rev k) d) := by
  intro sh
  have a := hs 0 (by omega)
  rw [W.swap,W.columns.start] at a
  have e := sh 1 (by omega)
  rw [Nat.add_sub_cancel,W.columns.first_max hs] at e
  have := W.hn
  omega

end Palintiples
