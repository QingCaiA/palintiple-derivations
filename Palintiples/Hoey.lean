import Palintiples.Sufficient
import Palintiples.Boundary

namespace Palintiples
variable {n b k N B : Nat} {d c : Nat → Nat}

theorem Columns.ends (P : Columns n b k (rev k) d c) (h : Aligned k (rev k) c) :
    2 ≤ k ∧ d k = n*d 0 ∧ d 1 + 1 = d 0 ∧ d (k-1) + 1 = d k := by
  obtain ⟨q,r,T⟩ := P.pattern h
  have hk : 2 ≤ k := by
    have h2 := T.penult
    have h0 := T.start
    by_cases e : k ≤ 1
    · rw [show k-1 = 0 by omega] at h2
      omega
    · omega
  have h2 : r 2 = 1 := by
    rcases T.bits 2 (by omega) with z|z
    · have e := T.runs 1 (by omega) (by omega) (T.start.trans z.symm)
      change r 1 = r 0 at e
      rw [T.first,T.start] at e
      contradiction
    · exact z
  have f := T.formula 1 (by omega)
  rw [show k-1+1=k by omega,T.last,T.first,show r (1+1)=1 from h2] at f
  have g := T.formula (k-1) (by omega)
  rw [show k-(k-1)+1=2 by omega,show k-1+1=k by omega,T.penult,T.last,h2] at g
  have h0 : d 0 = q := by simpa [T.start,T.stop,T.first] using T.formula 0 (by omega)
  have ht : d k = q*n := by simpa [T.last,T.stop,T.first] using T.formula k (by omega)
  simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] at f g
  exact ⟨hk,by rw [h0,ht,Nat.mul_comm],f.trans h0.symm,g.trans ht.symm⟩

theorem Lift.endpoints {f : Nat → Nat} (H : Lift N B k f)
    (hk : 2 ≤ k) (h1 : f 1+1 = f 0) (h2 : f (k-1)+1 = f k)
    (hne : f 0 ≠ f k) :
    N = f 0+f k ∧ N < B ∧ ∃ a, 0 < a ∧ modulus N*a + N*f k = B*f 0 := by
  obtain ⟨D,C,P,h⟩ := H
  have hu : C 1 = f 0 := h 0 (by omega)
  have ht := h k (Nat.le_refl _)
  have hx : C 2+1 = f 0 := (congrArg (· + 1) (h 1 (by omega))).trans h1
  have hy : C (k+1-1)+1 = f k := by
    rw [show k+1-1=k-1+1 by omega,h _ (by omega)]
    exact h2
  refine ⟨boundary P (by omega) hu ht hx hy hne,P.hb,D 0,P.units,?_⟩
  have e := P.pair 0 (by omega)
  rw [P.swap,P.stop,P.start,ht] at e
  simpa only [Nat.mul_zero,Nat.add_zero,modulus,hu] using e

private theorem extract {a b q x y : Nat} (hb : 1 < b) (h : q ∣ b)
    (ha : 0 < a) (e : modulus b*a + x*q = y*q) :
    ∃ u, 0 < u ∧ y = x + modulus b*u := by
  have hc := (coprime_base hb).symm.coprime_dvd_left h
  have hq := Nat.pos_of_dvd_of_pos h (Nat.zero_lt_of_lt hb)
  have hd : q ∣ modulus b*a := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_left q x)).mp
    rw [e]
    exact Nat.dvd_mul_left _ _
  obtain ⟨u,hu⟩ := hc.dvd_of_dvd_mul_left hd
  refine ⟨u,Nat.pos_of_mul_pos_left (show 0 < q*u by omega),?_⟩
  apply Nat.mul_right_cancel hq
  rw [← e,hu]
  grind

/-- All singly-derived Hoey lifts. -/
theorem hoey (W : Palintiple n b k d) (hs : Symmetric n b k d) :
    Lift N B k d ↔ N = b ∧ ∃ u, 0 < u ∧ B = n*b + modulus b*u := by
  have P := W.columns
  have hb := Nat.lt_trans W.hn W.hb
  have base := P.base_eq hs
  have hd : d 0 ∣ b := base.symm ▸ Nat.dvd_mul_left _ _
  obtain ⟨hk,ht,hx,hy⟩ := P.ends hs
  have hle := Nat.mul_lt_mul_of_pos_right W.hn P.units
  rw [Nat.one_mul] at hle
  constructor
  · intro H
    obtain ⟨e,_,a,ha,f⟩ := H.endpoints hk hx hy (by omega)
    have hN : N = b := by rw [base,Nat.succ_mul]; omega
    refine ⟨hN,extract hb hd ha (a:=a) ?_⟩
    rw [hN,ht] at f
    rw [Nat.mul_comm n b,Nat.mul_assoc]
    exact f
  · rintro ⟨rfl,u,hu,e⟩
    apply P.forward_lift hs e
    have := Nat.mul_pos (show 0 < modulus N from Nat.mul_pos (Nat.succ_pos N) (by omega)) hu
    omega

/-- The exact criterion for reversed Hoey lifts, including the first residue. -/
theorem rho_hoey (W : Palintiple n b k d) (hs : Symmetric n b k d) :
    Lift N B k (fun i => d (k-i)) ↔
      N = b ∧ b < B ∧ ∃ u, 0 < u ∧ n*B = b + modulus b*u := by
  have P := W.columns
  have hb := Nat.lt_trans W.hn W.hb
  have base := P.base_eq hs
  have hd : d 0 ∣ b := base.symm ▸ Nat.dvd_mul_left _ _
  obtain ⟨hk,ht,hx,hy⟩ := P.ends hs
  have hle := Nat.mul_lt_mul_of_pos_right W.hn P.units
  rw [Nat.one_mul] at hle
  constructor
  · intro H
    have h := H.endpoints hk (by simpa using hy)
      (by rw [Nat.sub_self,show k-(k-1)=1 by omega]; exact hx)
      (by rw [Nat.sub_zero,Nat.sub_self]; omega)
    simp only [Nat.sub_zero,Nat.sub_self] at h
    obtain ⟨e,hB,a,ha,f⟩ := h
    have hN : N = b := by rw [base,Nat.succ_mul]; omega
    refine ⟨hN,by omega,extract hb hd ha (a:=a) ?_⟩
    rw [hN,ht] at f
    rw [Nat.mul_comm n B,Nat.mul_assoc]
    exact f
  · rintro ⟨rfl,hB,u,_,e⟩
    exact P.reverse_lift hs e hB

end Palintiples
