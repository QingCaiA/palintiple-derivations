import Palintiples.Template

namespace Palintiples

def modulus (b : Nat) := (b+1)*(b-1)

theorem modulus_eq {b : Nat} (hb : 1 < b) : b*b = modulus b+1 := by
  have e : b-1+1=b := by omega
  unfold modulus
  grind

/-- A prescribed positive carry block, in increasing order of column index.
Internal entries may vanish. The two boundary carries are supplied by Columns. -/
def Lift (N B k : Nat) (f : Nat → Nat) : Prop :=
  ∃ D C, Columns N B (k+1) (rev (k+1)) D C ∧ ∀ i, i ≤ k → C (i+1) = f i

def pad (k : Nat) (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i ≤ k then d i else 0

theorem pad_at {i k : Nat} {d : Nat → Nat} (h : i ≤ k) : pad k d (i+1) = d i := by
  simp [pad,h]

theorem pad_end (k : Nat) (d : Nat → Nat) : pad k d (k+2) = 0 := by
  simp [pad, show ¬ k+1 ≤ k by omega]

theorem pad_lt {b k : Nat} {d : Nat → Nat} (hb : 0 < b) (hd : ∀ i, i ≤ k → d i < b)
    (i : Nat) : pad k d i < b := by
  cases i with
  | zero => exact hb
  | succ i => simp only [pad]; split <;> first | exact hb | apply hd; assumption

private theorem pair_bound {b x y : Nat} (hb : 1 < b) (hx : x < b) (hy : y < b) :
    x + b*y ≤ modulus b := by
  have h := Nat.mul_le_mul_left b hy
  rw [Nat.mul_succ,modulus_eq hb] at h
  omega

theorem makeLift {b B k : Nat} {f : Nat → Nat} (hb : 1 < b) (hB : b < B)
    (hf : ∀ i, i ≤ k → f i < b) (pos : b*f k < B*f 0)
    (h : ∀ i, i ≤ k+1 →
      let c := pad k f
      let j := k+1-i
      ∃ u, modulus b*u + (c i + b*c j) = B*(c (i+1)+b*c (j+1)) ∧
        (c (i+1)+b*c (j+1) = modulus b → 0 < c i + b*c j)) :
    Lift b B k f := by
  let c := pad k f
  let D := fun i => (B*(c (i+1)+b*c (k+1-i+1))-(c i+b*c (k+1-i)))/modulus b
  have hm : 0 < modulus b := Nat.mul_pos (Nat.succ_pos b) (by omega)
  have hc := pad_lt (Nat.zero_lt_of_lt hb) hf
  have key (i : Nat) (hi : i ≤ k+1) :
      modulus b*D i + (c i+b*c (k+1-i)) = B*(c (i+1)+b*c (k+1-i+1)) ∧ D i < B := by
    obtain ⟨u,e,t⟩ := h i hi
    have eu : D i = u := by
      unfold D c
      rw [← e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hm]
    rw [eu]
    refine ⟨e, Nat.lt_of_mul_lt_mul_left (a:=modulus b) ?_⟩
    rw [Nat.mul_comm (modulus b) B]
    rcases Nat.eq_or_lt_of_le (pair_bound hb (hc (i+1)) (hc (k+1-i+1))) with eq|lt
    · have := t eq
      rw [eq] at e
      omega
    · have := Nat.mul_lt_mul_of_pos_left lt (Nat.zero_lt_of_lt hB)
      omega
  have h0 : c 0 = 0 := rfl
  have hend : c (k+1+1) = 0 := pad_end k f
  have hu : 0 < D 0 := by
    have e := (key 0 (by omega)).1
    rw [Nat.sub_zero,h0,hend,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
      show c (k+1) = f k from pad_at (by omega),show c (0+1) = f 0 from pad_at (by omega)] at e
    rw [Nat.add_zero] at e
    exact Nat.pos_of_mul_pos_left (show 0 < modulus b*D 0 by omega)
  have col (i : Nat) (hi : i ≤ k+1) :
      b*D (rev (k+1) i)+c i = D i + B*c (i+1) := by
    have a := (key i hi).1
    have t := (key (k+1-i) (by omega)).1
    rw [show k+1-(k+1-i)=i by omega] at t
    have bm := modulus_eq hb
    unfold rev
    apply Nat.mul_left_cancel hm
    grind
  refine ⟨D,c,⟨hb,hB,rfl,rev_inv _,fun i hi => (key i hi).2,hu,?_,h0,hend,col⟩,
    fun i hi => pad_at hi⟩
  have e := col (k+1) (by omega)
  simp only [rev,Nat.sub_self,hend,Nat.mul_zero,Nat.add_zero] at e
  have := Nat.mul_pos (Nat.zero_lt_of_lt hb) hu
  omega

variable {n b k : Nat} {d c : Nat → Nat}

theorem Columns.bridge (P : Columns n b k (rev k) d c) (hs : Aligned k (rev k) c)
    (i : Nat) (hi : i ≤ k+1) :
    let C := pad k d
    let j := k+1-i
    ∃ w, w < n ∧ n*(C (j+1)+b*C (i+1)) = C i + b*C j + modulus b*w := by
  have hb := Nat.lt_trans P.hn P.hb
  have top : n*d 0 = d k := by
    have e := P.col k (by omega)
    have h := hs 0 (by omega)
    rw [P.swap,P.start] at h
    simpa [rev,h,P.stop] using e
  dsimp only
  by_cases iz : i = 0
  · subst i
    refine ⟨0,by have := P.hn; omega,?_⟩
    simp [pad, show ¬ k+1 ≤ k by omega, ← top, Nat.mul_left_comm]
  by_cases ik : i = k+1
  · subst i
    refine ⟨0,by have := P.hn; omega,?_⟩
    simp [pad, show ¬ k+1 ≤ k by omega, top]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
  have h1 := P.col a (by omega)
  have h2 := P.col (k-(a+1)) (by omega)
  unfold rev at h1 h2
  rw [show k-(k-(a+1))=a+1 by omega,
    show k-(a+1)+1=k-a by omega,
    show c (k-a) = c a from hs a (by omega),
    show c (k-(a+1)) = c (a+1) from hs (a+1) (by omega)] at h2
  refine ⟨c a,P.bound _ (by omega),?_⟩
  rw [show k+1-(a+1)=k-a by omega,pad_at (by omega),pad_at (by omega),
      pad_at (by omega),show k-a=k-(a+1)+1 by omega, pad_at (by omega)]
  rw [show k-(a+1)+1=k-a by omega]
  have := modulus_eq hb
  grind

theorem flip_pad {f : Nat → Nat} (i : Nat) (hi : i ≤ k+2) :
    pad k (fun j => f (k-j)) i = pad k f (k+2-i) := by
  cases i with
  | zero => simp [pad, show ¬ k+1 ≤ k by omega]
  | succ i =>
    by_cases h : i ≤ k
    · rw [pad_at h,show k+2-(i+1) = k-i+1 by omega,pad_at (by omega)]
    · rw [show i = k+1 by omega,Nat.sub_self,pad_end]; rfl

end Palintiples
