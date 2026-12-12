import Palintiples.Lift

namespace Palintiples

theorem coprime_base {b : Nat} (hb : 1 < b) : Nat.Coprime (modulus b) b := by
  have h : Nat.gcd (modulus b) b ∣ b*b :=
    Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ _) _
  rw [modulus_eq hb] at h
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr h)

theorem coprime_reverse {n b B : Nat} (hb : 1 < b)
    (h : ∃ u, n*B = b + modulus b*u) : Nat.Coprime n (modulus b) := by
  obtain ⟨u,e⟩ := h
  have d : Nat.gcd n (modulus b) ∣ b := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd
      (Nat.gcd_dvd_right n (modulus b)) u)).mp
    rw [← e]
    exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
  exact Nat.dvd_one.mp (show Nat.gcd n (modulus b) ∣ 1 by
    rw [← (coprime_base hb).gcd_eq_one]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) d)

private theorem max_swap {b x y : Nat} (hb : 1 < b) (hx : x < b) (hy : y < b)
    (h : x+b*y = modulus b) : y+b*x = modulus b := by
  have w := Nat.mul_le_mul_left b hy
  rw [Nat.mul_succ,modulus_eq hb] at w
  have e : x+1 = b := by omega
  have f : b*(y+1) = b*b := by rw [Nat.mul_succ,modulus_eq hb]; omega
  have g := Nat.mul_left_cancel (Nat.zero_lt_of_lt hb) f
  rw [show y = x by omega] at h ⊢
  exact h

private theorem forwardDigit {n b B u w x y a : Nat} (hb : 1 < b) (hx : x < b) (hy : y < b)
    (hw : w < n) (hB : B = n*b + modulus b*u)
    (e : n*(y+b*x) = a + modulus b*w) :
    ∃ D, modulus b*D+a = B*(x+b*y) ∧ (x+b*y = modulus b → 0 < a) := by
  have bm := modulus_eq hb
  refine ⟨n*y+w+u*(x+b*y),by grind,?_⟩
  intro full
  rw [max_swap hb hx hy full] at e
  have := Nat.mul_lt_mul_of_pos_left hw (show 0 < modulus b from
    Nat.mul_pos (Nat.succ_pos b) (by omega))
  rw [Nat.mul_comm n] at e
  omega

private theorem reverseDigit {n b B u w x y a : Nat} (hb : 1 < b) (hx : x < b) (hy : y < b)
    (hw : w < n) (hB : n*B = b + modulus b*u)
    (e : n*a = y+b*x + modulus b*w) :
    ∃ D, modulus b*D+a = B*(x+b*y) ∧ (x+b*y = modulus b → 0 < a) := by
  have bm := modulus_eq hb
  have z : n*(B*(x+b*y)) + modulus b*w = n*a + modulus b*(y+u*(x+b*y)) := by
    calc
      _ = (b+modulus b*u)*(x+b*y) + modulus b*w := by rw [← hB]; ac_rfl
      _ = _ := by grind
  have test : n ∣ modulus b*(y+u*(x+b*y)+(n-w)) := by
    rw [Nat.mul_add]
    have h : n-w+w = n := by omega
    have t : n ∣ modulus b*(y+u*(x+b*y)) + modulus b*(n-w) := by
      apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right n a)).mpr
      have eq : modulus b*(y+u*(x+b*y)) + modulus b*(n-w)+n*a =
          n*(B*(x+b*y)+modulus b) := by grind
      rw [eq]
      exact Nat.dvd_mul_right _ _
    exact t
  have div := (coprime_reverse hb ⟨u,hB⟩).dvd_of_dvd_mul_left test
  have lo := Nat.le_of_dvd (show 0 < y+u*(x+b*y)+(n-w) by omega) div
  have h : n ∣ (y+u*(x+b*y)-w) := by
    apply (Nat.dvd_add_left (Nat.dvd_refl n)).mp
    rw [show y+u*(x+b*y)-w+n = y+u*(x+b*y)+(n-w) by omega]
    exact div
  obtain ⟨D,hD⟩ := h
  have eq : y+u*(x+b*y) = n*D+w := by omega
  refine ⟨D,?_,?_⟩
  · apply Nat.mul_left_cancel (show 0 < n by omega)
    rw [eq] at z
    grind
  · intro full
    rw [max_swap hb hx hy full] at e
    have hm : 0 < modulus b := Nat.mul_pos (Nat.succ_pos b) (by omega)
    exact Nat.pos_of_mul_pos_left (show 0 < n*a by omega)

variable {n b k B u : Nat} {d c : Nat → Nat}

theorem Columns.forward_lift (P : Columns n b k (rev k) d c) (hs : Aligned k (rev k) c)
    (hB : B = n*b + modulus b*u) (hgt : n*b < B) : Lift b B k d := by
  have hb := Nat.lt_trans P.hn P.hb
  have bc := pad_lt (Nat.zero_lt_of_lt hb) P.digits
  have hle : b ≤ n*b := Nat.le_mul_of_pos_left b (Nat.zero_lt_of_lt P.hn)
  apply makeLift hb (by omega) P.digits
  · have e := P.col k (by omega)
    have h := hs 0 (by omega)
    rw [P.swap,P.start] at h
    have top : n*d 0 = d k := by simpa [rev,h,P.stop] using e
    rw [← top,Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hgt P.units
  · intro i hi
    obtain ⟨w,hw,e⟩ := P.bridge hs i hi
    exact forwardDigit hb (bc _) (bc _) hw hB e

theorem Columns.reverse_lift (P : Columns n b k (rev k) d c) (hs : Aligned k (rev k) c)
    (hB : n*B = b + modulus b*u) (hgt : b < B) :
    Lift b B k (fun i => d (k-i)) := by
  have hb := Nat.lt_trans P.hn P.hb
  have hf : ∀ i, i ≤ k → d (k-i) < b := fun i _ => P.digits _ (by omega)
  have bc := pad_lt (d:=fun i => d (k-i)) (Nat.zero_lt_of_lt hb) hf
  apply makeLift hb hgt hf
  · have e := P.col k (by omega)
    have h := hs 0 (by omega)
    rw [P.swap,P.start] at h
    have top : n*d 0 = d k := by simpa [rev,h,P.stop] using e
    rw [Nat.sub_self,Nat.sub_zero,← top]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hgt P.units)
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt P.hn)))
  · intro i hi
    obtain ⟨w,hw,e⟩ := P.bridge hs i hi
    dsimp only
    apply reverseDigit hb (bc _) (bc _) hw hB
    rw [flip_pad _ (by omega),flip_pad (k+1-i) (by omega),
        flip_pad (i+1) (by omega),flip_pad (k+1-i+1) (by omega),
        show k+2-i=k+1-i+1 by omega,show k+2-(k+1-i)=i+1 by omega,
        show k+2-(i+1)=k+1-i by omega,show k+2-(k+1-i+1)=i by omega]
    exact e

end Palintiples
