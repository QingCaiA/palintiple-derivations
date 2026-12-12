import Palintiples.Statement

namespace Palintiples
variable {n b k q : Nat} {d c r : Nat → Nat}

/-- Padded version of Holt's binary template. Index k+1 is a sentinel.
The natural-number digit equation is written without truncated subtraction. -/
structure Pattern (n b k : Nat) (d : Nat → Nat) (q : Nat) (r : Nat → Nat) : Prop where
  base : b = (n+1)*q
  bits : ∀ i, i ≤ k+1 → r i = 0 ∨ r i = 1
  symm : ∀ i, i ≤ k → r (k-i) = r i
  start : r 0 = 0
  last : r k = 0
  stop : r (k+1) = 0
  first : r 1 = 1
  penult : r (k-1) = 1
  runs : ∀ i, 0 < i → i < k → r (i-1) = r (i+1) → r i = r (i-1)
  formula : ∀ i, i ≤ k → d i + r i = q*(r (i+1)+n*r (k-i+1))

theorem Columns.pattern (P : Columns n b k (rev k) d c)
    (h : Aligned k (rev k) c) : ∃ q r, Pattern n b k d q r := by
  let r := fun i => if c i = 0 then 0 else 1
  have hm : 0 < n-1 := by have := P.hn; omega
  have hq := P.base_eq h
  have hc (i : Nat) (hi : i ≤ k+1) : c i = (n-1)*r i := by
    by_cases hi' : i ≤ k
    · rcases P.binary h i hi' with e|e
      · simp [r,e]
      · simp [r,e,Nat.ne_of_gt hm]
    · simp [show i = k+1 by omega,r,P.stop]
  have bits (i : Nat) : r i = 0 ∨ r i = 1 := by unfold r; split <;> simp
  have hs (i : Nat) (hi : i ≤ k) : r (k-i) = r i := by
    have e : c (k-i) = c i := h i hi
    simp [r,e]
  have h1 : r 1 = 1 := by simp [r,P.first_max h,Nat.ne_of_gt hm]
  have h0 : r 0 = 0 := by simp [r,P.start]
  have hk : 1 ≤ k := by
    by_cases e : k = 0
    · have he := P.stop
      rw [e] at he
      change c 1 = 0 at he
      have := P.first_pos h
      omega
    · omega
  have formula (i : Nat) (hi : i ≤ k) :
      d i + r i = d 0*(r (i+1)+n*r (k-i+1)) := by
    have e := P.reduced hq i hi
    unfold rev at e
    rw [hc i (by omega), hc (i+1) (by omega), hc (k-i+1) (by omega)] at e
    apply Nat.mul_left_cancel hm
    grind
  refine ⟨d 0,r,hq,fun i _ => bits i,hs,h0,(hs 0 (by omega)).trans h0,
    by simp [r,P.stop],h1,(hs 1 hk).trans h1,?_,formula⟩
  intro i hi hik same
  have e := formula i (by omega)
  rw [show k-i+1 = k-(i-1) by omega, hs (i-1) (by omega), ← same] at e
  have l := P.digits i (by omega)
  have hr := bits i
  rcases bits (i-1) with a|a
  · simp [a] at e
    omega
  · rw [a] at e
    have : d i + r i = b := by grind
    omega

theorem Pattern.columns (T : Pattern n b k d q r) (hn : 1 < n) (hb : n < b) :
    Columns n b k (rev k) d (fun i => (n-1)*r i) := by
  have hq : 0 < q := Nat.pos_of_mul_pos_left (T.base ▸ Nat.zero_lt_of_lt hb)
  have h0 : d 0 = q := by simpa [T.start,T.stop,T.first] using T.formula 0 (by omega)
  have hk : d k = q*n := by simpa [T.last,T.stop,T.first] using T.formula k (by omega)
  have e := T.base
  refine ⟨hn,hb,rfl,rev_inv k,?_,by omega,by rw [hk]; exact Nat.mul_pos hq (by omega),
    by simp [T.start],by simp [T.stop],?_⟩
  · intro i hi
    have f := T.formula i hi
    have nq : 0 < n*q := Nat.mul_pos (by omega) hq
    rw [Nat.succ_mul] at e
    rcases T.bits (i+1) (by omega) with a|a <;>
      rcases T.bits (k-i+1) (by omega) with w|w <;>
      simp only [a,w,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero,
        Nat.mul_add,Nat.mul_comm q n] at f
    · omega
    · omega
    · omega
    · have hip : 0 < i := by
        by_cases z : i = 0
        · simp [z,T.stop] at w
        · omega
      have hik : i < k := by
        by_cases z : i = k
        · simp [z,T.stop] at a
        · omega
      rw [show k-i+1 = k-(i-1) by omega, T.symm _ (by omega)] at w
      have := T.runs i hip hik (w.trans a.symm)
      omega
  · intro i hi
    have f := T.formula i hi
    have g := T.formula (k-i) (by omega)
    rw [show k-(k-i) = i by omega,T.symm i hi] at g
    have h : n-1+1 = n := by omega
    unfold rev
    grind

/-- Conjecture 3, with no palintiple assumption on the right. -/
theorem holt_three (hn : 1 < n) (hb : n < b) :
    (Palintiple n b k d ∧ Symmetric n b k d) ↔ ∃ q r, Pattern n b k d q r := by
  constructor
  · rintro ⟨W,h⟩
    exact W.columns.pattern h
  · rintro ⟨q,r,T⟩
    have W := (T.columns hn hb).word
    exact ⟨W, (holt_iff W).mpr ⟨q,T.base⟩⟩

theorem symmetric_exists (hn : 1 < n) (hb : n < b) :
    (∃ k d, Palintiple n b k d ∧ Symmetric n b k d) ↔ n+1 ∣ b := by
  constructor
  · rintro ⟨k,d,W,h⟩
    exact (holt_iff W).mp h
  · rintro ⟨q,hq⟩
    have h : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ Nat.zero_lt_of_lt hb)
    let d := fun i => if i = 0 then q else if i = 1 then q-1 else
      if i = 2 then q*n-1 else q*n
    let r := fun i : Nat => if i = 1 ∨ i = 2 then 1 else 0
    refine ⟨3,d,(holt_three hn hb).mpr ⟨q,r,hq,?_,?_,rfl,rfl,rfl,rfl,rfl,?_,?_⟩⟩
    · intro i _; unfold r; split <;> simp
    · intro i hi
      unfold r
      split <;> split <;> omega
    · intro i hi hik
      unfold r
      grind
    · intro i hi
      have v := Nat.mul_pos h (show 0 < n by omega)
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> simp [d,r] <;> omega

end Palintiples
