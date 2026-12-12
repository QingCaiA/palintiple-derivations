import Palintiples.Core
import Palintiples.Blocks

/-!
Turn the carry positions from `blocks` into an actual multiplication.
For an incoming carry a and paired outgoing carries x,y, let
t = (q(x+y)-a)/(n-1). The two digits are qy+t and qx+t.
-/

namespace Palintiples

private theorem offset {m q a s : Nat} (hq : 0 < q)
    (ha : a ≤ m) (hs : 0 < s) (hs' : s < 2*m) (hr : (q*s) % m = a % m) :
    let t := (q*s-a)/m
    m*t+a = q*s ∧ t < 2*q := by
  have le : a ≤ q*s := by
    by_cases h : q*s < a
    · rw [Nat.mod_eq_of_lt (show q*s < m by omega)] at hr
      by_cases b : a = m
      · rw [b, Nat.mod_self] at hr
        have := Nat.mul_pos hq hs
        omega
      · rw [Nat.mod_eq_of_lt (show a < m by omega)] at hr
        omega
    · omega
  have e : m*((q*s-a)/m)+a = q*s := by
    have h := Nat.div_add_mod (q*s-a) m
    rw [Nat.sub_mod_eq_zero_of_mod_eq hr] at h
    omega
  refine ⟨e, Nat.lt_of_mul_lt_mul_left (a:=m) ?_⟩
  have h := Nat.mul_lt_mul_of_pos_left hs' hq
  rw [show q*(2*m) = m*(2*q) by ac_rfl] at h
  omega

private theorem digitsOfWalk {n q k : Nat} {p c : Nat → Nat}
    (hn : 1 < n) (hq : 0 < q)
    (hp : p 0 = k) (hi : ∀ i, i ≤ k → p i ≤ k ∧ p (p i) = i)
    (c0 : c 0 = 0) (ck : c (k+1) = 0) (c1 : c 1 = n-1)
    (hc : ∀ i, i ≤ k → c i ≤ n-1 ∧ c (p i) = c i ∧
      (q*(c (i+1)+c (p i+1))) % (n-1) = c i % (n-1) ∧
      0 < c (i+1)+c (p i+1) ∧ c (i+1)+c (p i+1) < 2*(n-1)) :
    ∃ d, Columns n ((n+1)*q) k p d c := by
  let t := fun i => (q*(c (i+1)+c (p i+1))-c i)/(n-1)
  let d := fun i => q*c (p i+1)+t i
  have hm : 0 < n-1 := by omega
  have hb : n < (n+1)*q := Nat.le_mul_of_pos_right _ hq
  have bounds (i : Nat) (h : i ≤ k) :
      (n-1)*t i+c i = q*(c (i+1)+c (p i+1)) ∧ t i < 2*q := by
    obtain ⟨ha, _, hr, hs, hs'⟩ := hc i h
    exact offset hq ha hs hs' hr
  have hsub : n-1+1 = n := by omega
  have hbound (j : Nat) (h : j ≤ k+1) : c j ≤ n-1 := by
    by_cases he : j = k+1
    · rw [he, ck]; omega
    · exact (hc j (by omega)).1
  refine ⟨d, hn, hb, hp, hi, ?_, ?_, ?_, c0, ck, ?_⟩
  · intro i h
    have w := (bounds i h).2
    have le := Nat.mul_le_mul_left q (hbound (p i+1) (Nat.succ_le_succ (hi i h).1))
    have e : (n+1)*q = q*(n-1)+2*q := by grind
    unfold d
    omega
  · have e := (bounds 0 (Nat.zero_le _)).1
    rw [hp, ck, c0, show 0+1 = 1 from rfl, c1, Nat.add_zero, Nat.add_zero] at e
    have h : 0 < (n-1)*t 0 := e.symm ▸ Nat.mul_pos hq hm
    have := Nat.pos_of_mul_pos_left h
    unfold d
    omega
  · have e := (hi 0 (Nat.zero_le _)).2
    rw [hp] at e
    unfold d
    rw [e, show 0+1 = 1 from rfl, c1]
    have := Nat.mul_pos hq hm
    omega
  · intro i h
    have hpair : t (p i) = t i := by
      unfold t
      rw [(hi i h).2, (hc i h).2.1, Nat.add_comm (c (p i+1))]
    unfold d
    rw [(hi i h).2, hpair]
    have e := (bounds i h).1
    grind

/-- Every divisor z of n−1 coprime to q has a single multiplication
realizing all the multiples of (n−1)/z in the carry range. The construction
uses the four-digit reversal when z=1, and three-column blocks otherwise. -/
theorem realize {n q z : Nat} (hn : 1 < n) (hq : 0 < q) (hz : 1 ≤ z)
    (hd : z ∣ n-1) (hcop : Nat.Coprime z q) :
    ∃ (k : Nat) (p d c : Nat → Nat),
      (if z = 1 then k = 3 else k = 3*(z-1)+1) ∧
      Columns n ((n+1)*q) k p d c ∧
      ∀ v, v ≤ n-1 → (n-1) / z ∣ v → ∃ j, j ≤ k ∧ c j = v := by
  have hm : 0 < n-1 := by omega
  by_cases he : z = 1
  · subst z
    let c : Nat → Nat := fun i => if i = 1 ∨ i = 2 then n-1 else 0
    have h : ∃ d, Columns n ((n+1)*q) 3 (rev 3) d c := by
      apply digitsOfWalk (k:=3) (p:=rev 3) (c:=c) hn hq rfl (rev_inv 3) rfl rfl rfl
      intro i hi
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> simp [c, rev] <;> omega
    obtain ⟨d, h⟩ := h
    refine ⟨3, rev 3, d, c, by simp, h, ?_⟩
    intro v hv hdv
    rw [Nat.div_one] at hdv
    by_cases hzero : v = 0
    · exact ⟨0, by decide, hzero.symm⟩
    · have heq := Nat.le_of_dvd (show 0 < v by omega) hdv
      exact ⟨1, by decide, show n-1 = v by omega⟩
  · obtain ⟨k,p,c,hk,hp,hi,h0,hend,h1,hc,hv⟩ :=
      blocks hm hq (show 1 < z by omega) hd hcop
    obtain ⟨d,h⟩ := digitsOfWalk hn hq hp hi h0 hend h1 hc
    exact ⟨k,p,d,c,by simp [he, hk],h,hv⟩

end Palintiples
