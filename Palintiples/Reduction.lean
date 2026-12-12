import Palintiples.Core

namespace Palintiples
namespace Columns
variable {n b k : Nat} {p d c : Nat → Nat}

/-- After dividing out the content, the residual modulus is coprime to q.
This holds for every endpoint-swapping involution. -/
theorem primitive (P : Columns n b k p d c) {q : Nat} (hq : b = (n+1)*q) :
    ∃ t z, 0 < t ∧ 0 < z ∧ n-1 = t*z ∧ Nat.Coprime z q ∧
      ∀ i, i ≤ k+1 → t ∣ c i := by
  let t := content (n-1) c (k+2)
  have ht : t ∣ n-1 ∧ ∀ i, i < k+2 → t ∣ c i :=
    content_iff.mp (Nat.dvd_refl _)
  have hm : 0 < n-1 := by have := P.hn; omega
  have hp := Nat.pos_of_dvd_of_pos ht.1 hm
  obtain ⟨z, hz⟩ := ht.1
  have hzp := Nat.pos_of_mul_pos_left (show 0 < t*z by omega)
  refine ⟨t, z, hp, hzp, hz, ?_, fun i hi => ht.2 i (by omega)⟩
  let g := Nat.gcd z q
  have hgm : t*g ∣ n-1 := hz.symm ▸ Nat.mul_dvd_mul_left t (Nat.gcd_dvd_left z q)
  have hgt : t*g ∣ t := by
    apply content_iff.mpr
    refine ⟨hgm, fun i hi => ?_⟩
    by_cases h : i ≤ k
    · apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hgm (d i))).mpr
      rw [P.reduced hq i h, Nat.mul_comm q]
      exact Nat.mul_dvd_mul
        (Nat.dvd_add (ht.2 _ (by omega)) (Nat.dvd_mul_left_of_dvd
          (ht.2 _ (by have := (P.inv i h).1; omega)) _)) (Nat.gcd_dvd_right z q)
    · rw [show i = k+1 by omega, P.stop]
      exact Nat.dvd_zero _
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hp
    (show t*g ∣ t*1 by simpa only [Nat.mul_one] using hgt))

/-- Every carry in a symmetric reversal is a multiple of n-1.
The predecessor in a reversal is what makes the induction possible. -/
theorem conjecture_one (P : Columns n b k (rev k) d c)
    (hs : Aligned k (rev k) c) : ∀ i, i ≤ k → n-1 ∣ c i := by
  have hq := P.base_eq hs
  obtain ⟨t,z,hp,_,hz,hcop,ht⟩ := P.primitive hq
  have cancel (i : Nat) (hi : i ≤ k) (h : n-1 ∣ d 0 * c i) : n-1 ∣ c i := by
    obtain ⟨x, hx⟩ := ht i (by omega)
    rw [hz, hx, Nat.mul_left_comm (d 0)] at h
    rw [hz, hx]
    exact Nat.mul_dvd_mul_left t
      (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hp h))
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    cases i with
    | zero => rw [P.start]; exact Nat.dvd_zero _
    | succ j =>
      have back : n-1 ∣ c (rev k j+1) := by
        by_cases hj : j = 0
        · simp [hj, rev, P.stop]
        · rw [show rev k j+1 = rev k (j-1) by unfold rev; omega, hs _ (by omega)]
          exact ih _ (by omega) (by omega)
      have h := Nat.dvd_add (Nat.dvd_mul_right (n-1) (d j))
        (ih j (by omega) (by omega))
      rw [P.reduced hq j (by omega), Nat.mul_add] at h
      apply cancel _ hi
      exact (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd
        (Nat.dvd_mul_left_of_dvd back n) (d 0))).mp h

theorem binary_iff_dvd (P : Columns n b k p d c) :
    Binary n k c ↔ ∀ i, i ≤ k → n-1 ∣ c i := by
  constructor
  · intro h i hi
    rcases h i hi with e|e <;> simp [e]
  · intro h i hi
    have := P.bound i (by omega)
    by_cases e : c i = 0
    · exact Or.inl e
    · have := Nat.le_of_dvd (show 0 < c i by omega) (h i hi)
      omega

theorem binary (P : Columns n b k (rev k) d c)
    (hs : Aligned k (rev k) c) : Binary n k c :=
  P.binary_iff_dvd.mpr (P.conjecture_one hs)

end Columns
end Palintiples
