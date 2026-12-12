import Std

/-!
A family of involutions on digit positions. For each nonzero residue i mod z,
one triple of columns visits the carries m, (m/z) i, (m/z) (i/q mod z).
The two additional columns exchange the endpoints. The proof only needs
natural number arithmetic, including a small modular inverse lemma below.
-/

namespace Palintiples

private theorem bezoutNat (a b : Nat) :
    ∃ u v : Nat, a * u + Nat.gcd a b = b * v ∨ b * v + Nat.gcd a b = a * u := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, Or.inl (by simp)⟩
  | H1 a b _ ih =>
    obtain ⟨u, v, h⟩ := ih
    have eq : b * u = a * (b / a * u) + (b % a) * u := by
      rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.div_add_mod]
    refine ⟨b / a * u + v, u, ?_⟩
    rw [Nat.gcd_rec a b, Nat.mul_add, eq]
    omega

private theorem invModNat {z q : Nat} (hz : 1 < z) (h : Nat.Coprime z q) :
    ∃ u : Nat, (q * u) % z = 1 := by
  obtain ⟨x, y, he⟩ := bezoutNat z q
  rw [h.gcd_eq_one] at he
  cases he with
  | inl he =>
    exact ⟨y, by rw [← he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hz]⟩
  | inr he =>
    have e : z * x + q * (y * (z - 1)) = z * (q * y) + 1 := by
      rw [← he, ← Nat.mul_assoc, Nat.mul_sub, Nat.mul_one, Nat.mul_comm z (q * y)]
      have hl := Nat.le_mul_of_pos_right (q * y) (show 0 < z by omega)
      omega
    exact ⟨y * (z - 1), by
      rw [← Nat.mul_add_mod_self_left z x (q * (y * (z - 1))), e,
        Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hz]⟩

private theorem mulModCancel {a b z i : Nat} (h : (a * b) % z = 1) (hi : i < z) :
    (a * ((b * i) % z)) % z = i := by
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, h, Nat.one_mul, Nat.mod_eq_of_lt hi]

private def aCol (i : Nat) := 3 * i - 2
private def bCol (i : Nat) := 3 * i - 1
private def cCol (i : Nat) := 3 * i

private def rowPartner (z k : Nat) (f g : Nat → Nat) (j : Nat) : Nat :=
  if j = 0 then k
  else if j = k then 0
  else if j % 3 = 1 then aCol (z - (j+2) / 3)
  else if j % 3 = 2 then cCol (g ((j+1) / 3))
  else bCol (f (j / 3))

private def rowCarry (m k t : Nat) (f : Nat → Nat) (j : Nat) : Nat :=
  if k ≤ j then 0
  else if j % 3 = 1 then m
  else if j % 3 = 2 then t * ((j+1) / 3)
  else t * f (j / 3)

private theorem rowForm {i z k m t : Nat} {f g : Nat → Nat}
    (hk : k = 3*(z-1)+1) (hi : 0 < i) (hz : i < z) :
    let p := rowPartner z k f g
    let c := rowCarry m k t f
    p (aCol i) = aCol (z-i) ∧ p (bCol i) = cCol (g i) ∧ p (cCol i) = bCol (f i) ∧
    c (aCol i) = m ∧ c (bCol i) = t*i ∧ c (cCol i) = t*f i ∧
    c (aCol i + 1) = t*i ∧ c (bCol i + 1) = t*f i ∧
    (c (cCol i + 1) = m ∨ c (cCol i + 1) = 0) := by
  dsimp only [rowPartner, rowCarry, aCol, bCol, cCol]
  have hA : (3*i-2)%3 = 1 := by omega
  have hB : (3*i-1)%3 = 2 := by omega
  have hC : (3*i)%3 = 0 := by omega
  have h₁ : 3*i-2+1 = 3*i-1 := by omega
  have h₂ : 3*i-1+1 = 3*i := by omega
  simp only [h₁, h₂, hA, hB, hC, show 3*i-2+2 = 3*i by omega,
    show 3*i/3 = i by omega, show (3*i+1)%3 = 1 by omega]
  simp [show 3*i-2 ≠ 0 by omega, show 3*i-1 ≠ 0 by omega, show 3*i ≠ 0 by omega,
    show 3*i-2 ≠ k by omega, show 3*i-1 ≠ k by omega, show 3*i ≠ k by omega,
    show ¬ k ≤ 3*i-2 by omega, show ¬ k ≤ 3*i-1 by omega, show ¬ k ≤ 3*i by omega]
  omega

private def goodPair (m q k : Nat) (p c : Nat → Nat) (i j : Nat) : Prop :=
  i ≤ k ∧ j ≤ k ∧ p i = j ∧ p j = i ∧ c i ≤ m ∧ c j = c i ∧
  (q * (c (i+1)+c (j+1))) % m = c i % m ∧
  0 < c (i+1)+c (j+1) ∧ c (i+1)+c (j+1) < 2*m

private theorem goodPair_swap {m q k i j : Nat} {p c : Nat → Nat}
    (h : goodPair m q k p c i j) : goodPair m q k p c j i := by
  obtain ⟨hi,hj,hp,hp',hc,hc',hs⟩ := h
  refine ⟨hj,hi,hp',hp,by omega,hc'.symm,?_⟩
  rw [hc', Nat.add_comm (c (j+1))]
  exact hs

private theorem innerA {m q z k t i : Nat} {f g : Nat → Nat}
    (hm : 0 < m) (ht : t*z = m) (hk : k = 3*(z-1)+1)
    (hi : 0 < i) (hiz : i < z) :
    goodPair m q k (rowPartner z k f g) (rowCarry m k t f) (aCol i) (aCol (z-i)) := by
  obtain ⟨pi,_,_,ci,_,_,si,_⟩ := rowForm (m:=m) (t:=t) (f:=f) (g:=g) hk hi hiz
  obtain ⟨pj,_,_,cj,_,_,sj,_⟩ :=
    rowForm (m:=m) (t:=t) (f:=f) (g:=g) (i:=z-i) hk (by omega) (by omega)
  rw [show z-(z-i)=i by omega] at pj
  refine ⟨by unfold aCol; omega, by unfold aCol; omega, pi, pj, ?_⟩
  rw [ci, cj, si, sj, ← Nat.mul_add, show i + (z-i) = z by omega, ht,
    Nat.mod_self, Nat.mul_mod_left]
  omega

private theorem innerB {m q z k t i : Nat} {f g : Nat → Nat}
    (ht : t*z = m) (htp : 0 < t) (hk : k = 3*(z-1)+1)
    (hi : 0 < i) (hiz : i < z) (hg : 0 < g i) (hgz : g i < z)
    (hfg : f (g i) = i) (hf : 0 < f i) (hfz : f i < z)
    (hmod : (q * f i) % z = i) :
    goodPair m q k (rowPartner z k f g) (rowCarry m k t f) (bCol i) (cCol (g i)) := by
  obtain ⟨_,pi,_,_,ci,_,_,si,_⟩ := rowForm (m:=m) (t:=t) (f:=f) (g:=g) hk hi hiz
  obtain ⟨_,_,pj,_,_,cj,_,_,sj⟩ := rowForm (m:=m) (t:=t) (f:=f) (g:=g) hk hg hgz
  rw [hfg] at pj cj
  have hlow := Nat.mul_pos htp hf
  have hhigh : t * f i < m := ht ▸ Nat.mul_lt_mul_of_pos_left hfz htp
  have his : t * i < m := ht ▸ Nat.mul_lt_mul_of_pos_left hiz htp
  have hh : (q * (t * f i)) % m = (t * i) % m := by
    rw [Nat.mul_left_comm, ← ht, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        hmod, Nat.mod_eq_of_lt hiz]
  refine ⟨by unfold bCol; omega, by unfold cCol; omega, pi, pj, ?_⟩
  rw [ci, cj, si]
  cases sj with
  | inl h => rw [h, Nat.mul_add, Nat.add_mul_mod_self_right, hh]; omega
  | inr h => rw [h, Nat.add_zero, hh]; omega

private theorem columnCases {k z i : Nat} (hk : k = 3*(z-1)+1) (hi : i ≤ k) :
    i = 0 ∨ i = k ∨ ∃ j, 0 < j ∧ j < z ∧ (i = aCol j ∨ i = bCol j ∨ i = cCol j) := by
  by_cases h : i = 0 ∨ i = k
  · omega
  refine Or.inr (Or.inr ⟨(i+2)/3, ?_⟩)
  unfold aCol bCol cCol
  omega

/-- One walk realizes every multiple of `m / z` from 0 through m at once.
Its position involution exchanges the endpoints. Each pair has equal incoming
carries and the sum of its outgoing carries lies strictly between 0 and 2m. -/
theorem blocks {m q z : Nat} (hm : 0 < m) (_hq : 0 < q) (hz : 1 < z)
    (hd : z ∣ m) (hcop : Nat.Coprime z q) :
    ∃ (k : Nat) (p c : Nat → Nat), k = 3*(z-1)+1 ∧ p 0 = k ∧
      (∀ i, i ≤ k → p i ≤ k ∧ p (p i) = i) ∧ c 0 = 0 ∧ c (k+1) = 0 ∧ c 1 = m ∧
      (∀ i, i ≤ k → c i ≤ m ∧ c (p i) = c i ∧
        (q*(c (i+1)+c (p i+1))) % m = c i % m ∧
        0 < c (i+1)+c (p i+1) ∧ c (i+1)+c (p i+1) < 2*m) ∧
      ∀ v, v ≤ m → m / z ∣ v → ∃ j, j ≤ k ∧ c j = v := by
  obtain ⟨u, hu⟩ := invModNat hz hcop
  let k := 3*(z-1)+1
  let t := m / z
  let f := fun i => (u * i) % z
  let g := fun i => (q * i) % z
  let p := rowPartner z k f g
  let c := rowCarry m k t f
  have hk : k = 3*(z-1)+1 := rfl
  have ht : t*z = m := Nat.div_mul_cancel hd
  have htp : 0 < t := Nat.pos_of_mul_pos_right (ht ▸ hm : 0 < t*z)
  have hfg (i : Nat) (hi : i < z) : f (g i) = i :=
    mulModCancel (by rw [Nat.mul_comm u q]; exact hu) hi
  have hgf (i : Nat) (hi : i < z) : g (f i) = i := mulModCancel hu hi
  have hf (i : Nat) (hi : 0 < i) (hiz : i < z) : 0 < f i ∧ f i < z := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    have h := hgf i hiz
    by_cases he : f i = 0
    · rw [he] at h
      simp [g] at h
      omega
    · omega
  have hg (i : Nat) (hi : 0 < i) (hiz : i < z) : 0 < g i ∧ g i < z := by
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    have h := hfg i hiz
    by_cases he : g i = 0
    · rw [he] at h
      simp [f] at h
      omega
    · omega
  have h0 : p 0 = k := by simp [p, rowPartner]
  have hend : p k = 0 := by simp [p, rowPartner, show k ≠ 0 by omega]
  have hc0 : c 0 = 0 := by simp [c, rowCarry, f]
  have hck : c k = 0 := by simp [c, rowCarry]
  have hlast : c (k+1) = 0 := by simp [c, rowCarry]
  have hc1 : c 1 = m := by simp [c, rowCarry, show ¬ k ≤ 1 by omega]
  have endpoints : goodPair m q k p c 0 k := by
    refine ⟨by omega, by omega, h0, hend, ?_⟩
    rw [hc0, hck, hlast, show 0+1 = 1 from rfl, hc1, Nat.add_zero,
      Nat.mul_mod_left, Nat.zero_mod]
    omega
  have pairs (i : Nat) (hi : 0 < i) (hiz : i < z) :
      goodPair m q k p c (bCol i) (cCol (g i)) :=
    innerB ht htp hk hi hiz (hg i hi hiz).1 (hg i hi hiz).2 (hfg i hiz)
      (hf i hi hiz).1 (hf i hi hiz).2 (hgf i hiz)
  have allPairs (i : Nat) (hi : i ≤ k) : ∃ j, goodPair m q k p c i j := by
    rcases columnCases hk hi with rfl | rfl | ⟨j,hj,hjz,hj'⟩
    · exact ⟨k, endpoints⟩
    · exact ⟨0, goodPair_swap endpoints⟩
    rcases hj' with rfl | rfl | rfl
    · exact ⟨_, innerA hm ht hk hj hjz⟩
    · exact ⟨_, pairs j hj hjz⟩
    · have h := pairs (f j) (hf j hj hjz).1 (hf j hj hjz).2
      rw [hgf j hjz] at h
      exact ⟨_, goodPair_swap h⟩
  refine ⟨k, p, c, hk, h0, ?_, hc0, hlast, hc1, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,_,hj,hij,hji,_⟩ := allPairs i hi
    rw [hij]
    exact ⟨hj, hji⟩
  · intro i hi
    obtain ⟨j,_,_,hij,_,h⟩ := allPairs i hi
    rw [hij]
    exact h
  · intro v hv hdv
    by_cases hv0 : v = 0
    · exact ⟨0, by omega, hc0.trans hv0.symm⟩
    by_cases hvm : v = m
    · exact ⟨1, by omega, hc1.trans hvm.symm⟩
    obtain ⟨i, hi : v = t * i⟩ := hdv
    have hip : 0 < i := by
      by_cases he : i = 0
      · simp [he] at hi
        contradiction
      · omega
    have hiz : i < z := Nat.lt_of_mul_lt_mul_left (show t * i < t * z by omega)
    have h := rowForm (m:=m) (t:=t) (f:=f) (g:=g) hk hip hiz
    exact ⟨bCol i, by unfold bCol; omega, h.2.2.2.2.1.trans hi.symm⟩

end Palintiples
