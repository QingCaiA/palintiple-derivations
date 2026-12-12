import Palintiples.Template
import Palintiples.Shift

namespace Palintiples
variable {n b k q : Nat} {d c : Nat → Nat}

/-- Endpoints are decisive for the binary-carry condition. -/
theorem Columns.binary_branches (P : Columns n b k (rev k) d c) (h : Binary n k c) :
    c 1 = n-1 ∧
    ((c k = 0 ∧ b = (n+1)*d 0 ∧ Aligned k (rev k) c) ∨
     (c k = n-1 ∧ b = (n+1)*d 0 + n ∧ Shifted k c ∧ ¬ Aligned k (rev k) c)) := by
  have hm : 0 < n-1 := by have := P.hn; omega
  have e := P.pair 0 (Nat.zero_le _)
  simp only [P.swap,P.start,P.stop,Nat.mul_zero,Nat.add_zero] at e
  change (n+1)*(n-1)*d 0 + n*c k = b*c 1 at e
  have hp := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) hm) P.units
  have hc : 0 < c 1 := Nat.pos_of_mul_pos_left (show 0 < b*c 1 by
    rw [← e]; exact Nat.add_pos_left hp _)
  have hk : 1 ≤ k := by
    by_cases he : k = 0
    · have hf := P.stop
      rw [he] at hf
      exact False.elim (Nat.ne_of_gt hc hf)
    · omega
  have a : c 1 = n-1 := (h 1 hk).resolve_left (Nat.ne_of_gt hc)
  rw [a] at e
  refine ⟨a,?_⟩
  rcases h k (by omega) with z|z
  · have f : b = (n+1)*d 0 := by apply Nat.mul_right_cancel hm; grind
    exact Or.inl ⟨z,f,P.aligned_of_base ⟨_,f⟩⟩
  · have f : b = (n+1)*d 0+n := by apply Nat.mul_right_cancel hm; grind
    refine Or.inr ⟨z,f,P.shifted.mpr ?_,?_⟩
    · rw [f,Nat.add_sub_cancel]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hm))
        (Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · intro hs
      have hx := hs 0 (by omega)
      rw [P.swap,P.start,z] at hx
      omega

/-- The repaired item (3) in the four-way question. -/
theorem corrected (W : Palintiple n b k d) :
    (carries n b (rev k) d k = 0 ∧
      ∀ i, i ≤ k → n-1 ∣ carries n b (rev k) d i) ↔ Symmetric n b k d := by
  constructor
  · rintro ⟨h0,h⟩
    rcases (W.columns.binary_branches (W.columns.binary_iff_dvd.mpr h)).2 with a|a
    · exact a.2.2
    · have := W.hn
      have := a.1
      omega
  · intro h
    have e := h 0 (Nat.zero_le _)
    rw [W.swap,W.columns.start] at e
    exact ⟨e,(holt_one W h).1⟩

/-- A two-digit shifted-symmetric word with prescribed nonzero carry r. -/
theorem two_digits {r u : Nat} (hn : 1 < n) (hu : 0 < u)
    (hr : 0 < r) (hr' : r ≤ n-1) (he : (n-1)*u = q*r) :
    ∃ d c, Columns n ((n+1)*q+n) 1 (rev 1) d c ∧ c 1 = r := by
  have hm : 0 < n-1 := by omega
  have hq := Nat.pos_of_mul_pos_right (show 0 < q*r by rw [← he]; exact Nat.mul_pos hm hu)
  have le : u ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [he,Nat.mul_comm _ q]
    exact Nat.mul_le_mul_left q hr'
  let d := fun i : Nat => if i = 0 then u else n*u+r
  let c := fun i : Nat => if i = 1 then r else 0
  have hl := Nat.mul_le_mul_left n le
  have l := Nat.le_mul_of_pos_right (n+1) hq
  have h : n-1+1 = n := by omega
  refine ⟨d,c,⟨hn,by omega,rfl,rev_inv 1,?_,hu,show 0 < n*u+r by omega,rfl,rfl,?_⟩,rfl⟩
  · intro i _
    unfold d
    rw [Nat.succ_mul]
    split <;> omega
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> simp [rev,d,c] <;> grind

/-- Infinite family violating (3) ⇒ (4) as printed in Holt (2016), §7. -/
theorem shifted_counterexamples (hn : 1 < n) (hq : 0 < q) :
    let b := (n+1)*q+n
    ∃ d, Palintiple n b 1 d ∧ Binary n 1 (carries n b (rev 1) d) ∧
      Shifted 1 (carries n b (rev 1) d) ∧ ¬ Symmetric n b 1 d ∧ ¬ n+1 ∣ b := by
  obtain ⟨d,c,P,e⟩ := two_digits (q:=q) (r:=n-1) hn hq (by omega)
    (Nat.le_refl _) (Nat.mul_comm _ _)
  have h : Binary n 1 c := by
    intro i hi
    have a := P.start
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> omega
  have bad : ¬ n+1 ∣ (n+1)*q+n := by
    intro f
    have := Nat.le_of_dvd (show 0 < n by omega)
      ((Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr f)
    omega
  have W := P.word
  have hb : Binary n 1 (carries n ((n+1)*q+n) (rev 1) d) := by
    intro i hi
    rw [← P.canonical i (by omega)]
    exact h i hi
  have ns := fun a => bad ((holt_iff W).mp a)
  refine ⟨d,W,hb,?_,ns,bad⟩
  rcases (W.columns.binary_branches hb).2 with a|a
  · exact False.elim (ns a.2.2)
  · exact a.2.2.1

/-- Fixed parameters admitting at least one binary-carry reversal. -/
theorem binary_exists (hn : 1 < n) (hb : n < b) :
    (∃ k d, Palintiple n b k d ∧ Binary n k (carries n b (rev k) d)) ↔
    n+1 ∣ b ∨ n+1 ∣ b-n := by
  constructor
  · rintro ⟨k,d,W,h⟩
    rcases (W.columns.binary_branches h).2 with a|a
    · exact Or.inl ⟨d 0,a.2.1⟩
    · exact Or.inr ⟨d 0,by rw [a.2.1,Nat.add_sub_cancel]⟩
  · rintro (a | ⟨q,hq⟩)
    · obtain ⟨k,d,W,hs⟩ := (symmetric_exists hn hb).mpr a
      exact ⟨k,d,W,(holt_one W hs).2⟩
    · have hp := Nat.pos_of_mul_pos_left (show 0 < (n+1)*q by omega)
      obtain ⟨d,W,h,_⟩ := shifted_counterexamples hn hp
      rw [show b = (n+1)*q+n by omega]
      exact ⟨1,d,W,h⟩

theorem shifted_all_binary (hn : 1 < n) (hq : 0 < q) :
    (∀ k d, Palintiple n ((n+1)*q+n) k d →
      Binary n k (carries n ((n+1)*q+n) (rev k) d)) ↔ Nat.Coprime (n-1) q := by
  have hm : 0 < n-1 := by omega
  constructor
  · intro hall
    obtain ⟨r,u,_,hr,hu⟩ := Nat.exists_coprime (n-1) q
    have rp := Nat.pos_of_mul_pos_right (show 0 < r*Nat.gcd (n-1) q by omega)
    have up := Nat.pos_of_mul_pos_right (show 0 < u*Nat.gcd (n-1) q by omega)
    have gp := Nat.gcd_pos_of_pos_left q hm
    have le : r ≤ n-1 := hr ▸ Nat.le_mul_of_pos_right r gp
    obtain ⟨d,c,P,e⟩ := two_digits (q:=q) hn up rp le (by grind)
    have h := hall 1 d P.word 1 (by omega)
    rw [← P.canonical 1 (by omega),e] at h
    apply Nat.mul_left_cancel rp
    rw [Nat.mul_one]
    change r*Nat.gcd (n-1) q = r
    omega
  · intro cop k d W
    have P := W.columns
    have sh : Shifted k (carries n ((n+1)*q+n) (rev k) d) := by
      apply P.shifted.mpr
      rw [Nat.add_sub_cancel]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hm))
        (Nat.dvd_gcd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    apply P.binary_iff_dvd.mpr
    intro i hi
    have f := P.shift_dvd sh i hi
    rw [Nat.add_sub_cancel,Nat.mul_assoc] at f
    exact cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos n) f)

end Palintiples
