import Palintiples.Hoey
import Palintiples.Shift

namespace Palintiples
variable {n b k N B : Nat} {d f : Nat → Nat}

theorem lift_iff :
    Lift N B k f ↔ ∃ D, Palintiple N B (k+1) D ∧
      ∀ i, i ≤ k → carries N B (rev (k+1)) D (i+1) = f i := by
  constructor
  · rintro ⟨D,C,P,h⟩
    refine ⟨D,P.word,fun i hi => ?_⟩
    rw [← P.canonical _ (by omega),h _ hi]
  · rintro ⟨D,W,h⟩
    exact ⟨D,_,W.columns,h⟩

theorem Lift.asymmetric (H : Lift N B k f) (hp : 0 < f k) (hne : f 0 ≠ f k) :
    ∃ D, Palintiple N B (k+1) D ∧
      (∀ i, i ≤ k → carries N B (rev (k+1)) D (i+1) = f i) ∧
      ¬ Symmetric N B (k+1) D ∧ ¬ Shifted (k+1) (carries N B (rev (k+1)) D) := by
  obtain ⟨D,W,h⟩ := lift_iff.mp H
  refine ⟨D,W,h,?_,?_⟩
  · intro hs
    have e := hs 0 (by omega)
    rw [W.swap,W.columns.start,h k (by omega)] at e
    omega
  · intro hs
    have e := hs 1 (by omega)
    rw [Nat.add_sub_cancel,h k (by omega)] at e
    exact hne ((h 0 (by omega)).symm.trans e.symm)

theorem unique_lift {u v a z : Nat → Nat}
    (P : Columns N B (k+1) (rev (k+1)) u a)
    (Q : Columns N B (k+1) (rev (k+1)) v z)
    (hu : ∀ i, i ≤ k → a (i+1) = f i)
    (hv : ∀ i, i ≤ k → z (i+1) = f i) :
    ∀ i, i ≤ k+1 → u i = v i := by
  have eq (i : Nat) (hi : i ≤ k+2) : a i = z i := by
    by_cases e : i = k+2
    · rw [e,P.stop,Q.stop]
    cases i with
    | zero => rw [P.start,Q.start]
    | succ j => rw [hu _ (by omega),hv _ (by omega)]
  intro i hi
  have a1 := P.pair i hi
  have a2 := Q.pair i hi
  have := (P.inv i hi).1
  rw [eq i (by omega),eq (rev (k+1) i) (by omega),eq (i+1) (by omega),
    eq (rev (k+1) i+1) (by omega)] at a1
  apply Nat.mul_left_cancel (Nat.mul_pos (Nat.succ_pos N)
    (show 0 < N-1 by have := P.hn; omega))
  exact Nat.add_right_cancel (Nat.add_right_cancel (a1.trans a2.symm))

/-- With M=b²-1, t is the least residue solving nt ≡ b mod M.
This resolves exactly when Holt's parameter alpha may be zero. -/
theorem first_residue {t : Nat} (W : Palintiple n b k d) (hs : Symmetric n b k d)
    (ht : t < modulus b) (he : n*t % modulus b = b) :
    Lift b t k (fun i => d (k-i)) ↔ ¬ n ∣ b := by
  have hb := W.hb
  have h1 := W.hn
  have hm : 0 < modulus b := Nat.mul_pos (Nat.succ_pos b) (by omega)
  have e := Nat.mod_add_div (n*t) (modulus b)
  rw [he] at e
  rw [rho_hoey W hs]
  constructor
  · rintro ⟨_,hgt,u,hu,key⟩ hd
    have cop := coprime_reverse (by omega : 1 < b) (B:=t) (n:=n) ⟨u,key⟩
    have hdiv : n ∣ modulus b*u := (Nat.dvd_add_iff_right hd).mpr
      (key ▸ Nat.dvd_mul_right n t)
    have low := Nat.le_of_dvd hu (cop.dvd_of_dvd_mul_left hdiv)
    have x := Nat.mul_lt_mul_of_pos_left ht (show 0 < n by omega)
    have y := Nat.mul_le_mul_left (modulus b) low
    rw [Nat.mul_comm n (modulus b)] at x
    omega
  · intro hd
    let u := n*t / modulus b
    have hu : 0 < u := by
      by_cases h : u = 0
      · change b + modulus b*u = n*t at e
        rw [h,Nat.mul_zero,Nat.add_zero] at e
        exact False.elim (hd ⟨t,e⟩)
      · exact Nat.pos_of_ne_zero h
    have hgt : b < t := by
      have bc := modulus_eq (by omega : 1 < b)
      have low := Nat.le_mul_of_pos_right (modulus b) hu
      have up := Nat.mul_lt_mul_of_pos_right hb (by omega : 0 < b)
      change b + modulus b*u = n*t at e
      exact Nat.lt_of_mul_lt_mul_left (show n*b < n*t by omega)
    exact ⟨rfl,hgt,u,hu,e.symm⟩

end Palintiples
