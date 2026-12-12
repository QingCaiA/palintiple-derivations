import Palintiples.Residue
import Palintiples.Padding
import Palintiples.Spectrum
import Palintiples.Sharp
import Palintiples.Cyclic

namespace Palintiples

/-- A singly-derived *asymmetric* target, stated at the numeral level. -/
def Derived (N B k : Nat) (f : Nat → Nat) : Prop :=
  ∃ D, Palintiple N B (k+1) D ∧
      (∀ i, i ≤ k → carries N B (rev (k+1)) D (i+1) = f i) ∧
      ¬ Symmetric N B (k+1) D ∧ ¬ Shifted (k+1) (carries N B (rev (k+1)) D)

theorem derived_iff {N B k : Nat} {f : Nat → Nat} (hp : 0 < f k) (hne : f 0 ≠ f k) :
    Derived N B k f ↔ Lift N B k f := by
  constructor
  · rintro ⟨D,W,h,_⟩
    exact lift_iff.mpr ⟨D,W,h⟩
  · exact fun H => H.asymmetric hp hne

/-- Complete classification for the two orientations in Holt §7. -/
theorem classification {n b k : Nat} {d : Nat → Nat}
    (W : Palintiple n b k d) (hs : Symmetric n b k d) (N B : Nat) :
    (Derived N B k d ↔ N = b ∧ ∃ u, 0 < u ∧ B = n*b + modulus b*u) ∧
    (Derived N B k (fun i => d (k-i)) ↔
      N = b ∧ b < B ∧ ∃ u, 0 < u ∧ n*B = b + modulus b*u) := by
  have top := (W.columns.ends hs).2.1
  have le := Nat.mul_lt_mul_of_pos_right W.hn W.units
  rw [Nat.one_mul, ← top] at le
  exact ⟨(derived_iff W.lead (Nat.ne_of_lt le)).trans (hoey W hs),
    (derived_iff (f:=fun i => d (k-i)) (by simpa using W.units)
      (by simpa using Nat.ne_of_gt le)).trans (rho_hoey W hs)⟩

end Palintiples
