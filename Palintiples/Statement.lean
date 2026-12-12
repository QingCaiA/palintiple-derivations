import Palintiples.Value
import Palintiples.Reduction
import Palintiples.Depth

namespace Palintiples

/-- A statement purely in terms of base-b values. Functions outside 0..k
are irrelevant. No carry hypothesis is part of the definition. -/
structure ProductWord (n b k : Nat) (p d : Nat → Nat) : Prop where
  hn : 1 < n
  hb : n < b
  swap : p 0 = k
  inv : ∀ i, i ≤ k → p i ≤ k ∧ p (p i) = i
  digits : ∀ i, i ≤ k → d i < b
  units : 0 < d 0
  lead : 0 < d k
  eqn : value b d (k+1) = n * value b (fun i => d (p i)) (k+1)

def carries (n b : Nat) (p d : Nat → Nat) := carry n b (fun i => d (p i))
abbrev Palintiple (n b k : Nat) (d : Nat → Nat) := ProductWord n b k (rev k) d
abbrev Symmetric (n b k : Nat) (d : Nat → Nat) :=
  Aligned k (rev k) (carries n b (rev k) d)

variable {n b k : Nat} {p d c : Nat → Nat}

theorem Columns.word (P : Columns n b k p d c) : ProductWord n b k p d := by
  refine ⟨P.hn,P.hb,P.swap,P.inv,P.digits,P.units,P.lead,?_⟩
  exact (value_iff_columns P.hn P.hb (x:=fun i => d (p i))
    (fun i hi => P.digits _ (P.inv i hi).1) P.digits).mpr ⟨c,P.start,P.stop,P.col⟩

theorem Columns.canonical (P : Columns n b k p d c) :
    ∀ i, i ≤ k+1 → c i = carries n b p d i :=
  carry_eq (x:=fun i => d (p i)) (Nat.zero_lt_of_lt P.hb) P.digits P.start P.col

theorem ProductWord.columns (W : ProductWord n b k p d) :
    Columns n b k p d (carries n b p d) := by
  obtain ⟨c,h0,he,h⟩ := (value_iff_columns W.hn W.hb (x:=fun i => d (p i))
    (fun i hi => W.digits _ (W.inv i hi).1) W.digits).mp W.eqn
  have P : Columns n b k p d c := ⟨W.hn,W.hb,W.swap,W.inv,W.digits,W.units,W.lead,h0,he,h⟩
  refine ⟨W.hn,W.hb,W.swap,W.inv,W.digits,W.units,W.lead,rfl,?_,?_⟩
  · rw [← P.canonical _ (by omega), he]
  · intro i hi
    rw [← P.canonical _ (by omega), ← P.canonical _ (by omega)]
    exact P.col i hi

theorem involution_iff (W : ProductWord n b k p d) :
    Aligned k p (carries n b p d) ↔ n+1 ∣ b := W.columns.alignment

/-- Holt's question following Theorem 6 in INTEGERS 14 A42. -/
theorem holt_iff (W : Palintiple n b k d) :
    Symmetric n b k d ↔ n+1 ∣ b := involution_iff W

/-- Conjecture 1 in arXiv:1410.2356v2, including the actual two values. -/
theorem holt_one (W : Palintiple n b k d) (hs : Symmetric n b k d) :
    (∀ i, i ≤ k → n-1 ∣ carries n b (rev k) d i) ∧
    Binary n k (carries n b (rev k) d) :=
  ⟨W.columns.conjecture_one hs, W.columns.binary hs⟩

theorem local_obstruction (W : Palintiple n b k d) {L : Nat} (hL : L ≤ k)
    (hs : ∀ i, i ≤ L → carries n b (rev k) d (k-i) = carries n b (rev k) d i)
    (hbad : ¬ Symmetric n b k d) :
    ∃ u v : Nat, 2 ≤ u ∧ u < v ∧ Nat.Coprime u v ∧
      carries n b (rev k) d 1 * v = (n-1)*u ∧
      v^(L+1) ∣ n-1 ∧ 3^(L+1) ≤ n-1 :=
  depth W.hn W.hb W.units W.columns.start W.columns.stop W.columns.bound
    W.columns.col hL hs (fun h => hbad ((holt_iff W).mpr h))

theorem local_to_global (W : Palintiple n b k d) {L : Nat} (hL : L ≤ k)
    (hsmall : n-1 < 3^(L+1)) :
    (∀ i, i ≤ L → carries n b (rev k) d (k-i) = carries n b (rev k) d i) ↔
      Symmetric n b k d := by
  constructor
  · intro hs
    apply Classical.byContradiction
    intro hbad
    obtain ⟨_,_,_,_,_,_,_,h⟩ := local_obstruction W hL hs hbad
    omega
  · exact fun hs i hi => hs i (by omega)

end Palintiples
