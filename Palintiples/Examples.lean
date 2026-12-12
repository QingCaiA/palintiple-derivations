import Palintiples.Core

namespace Palintiples

/- The units digit comes first in each list. The carry lists also record
   the zero after the last column. Only entries in range are used. -/
private theorem checkRange {k : Nat} {P : Nat → Prop}
    (h : ∀ j : Fin (k + 1), P j.val) : ∀ i, i ≤ k → P i :=
  fun i hi => h ⟨i, Nat.lt_succ_of_le hi⟩

def tableDigits (i : Nat) := [2, 26, 0, 2, 26].getD i 0
def tableCarries (i : Nat) := [0, 8, 0, 0, 8, 0].getD i 0

/-- Holt (2014), Table 1, base 29. The shifted-symmetric example satisfies
    item (3) but fails item (4) in the question in Holt (2016), §7. -/
theorem table_counterexample :
    Columns 9 29 4 (rev 4) tableDigits tableCarries ∧
    Binary 9 4 tableCarries ∧
    (∀ i, i ≤ 4 → (9 - 1) ∣ tableCarries i) ∧
    (∀ i, i ≤ 4 → tableCarries (4 - i + 1) = tableCarries i) ∧
    ¬ Aligned 4 (rev 4) tableCarries ∧ ¬ (9 + 1) ∣ 29 := by
  refine ⟨⟨by decide, by decide, rfl, rev_inv 4, ?_, by decide, by decide,
    rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, by decide⟩
  · apply checkRange; decide
  · apply checkRange; decide
  · unfold Binary; apply checkRange; decide
  · apply checkRange; decide
  · apply checkRange; decide
  · intro h
    exact (by decide : tableCarries (rev 4 0) ≠ tableCarries 0) (h 0 (by decide))

def depthDigits (i : Nat) :=
  [17, 22, 2772, 3699, 325, 2827, 812, 2901, 741, 324, 3694, 2771].getD i 0

def depthCarries (i : Nat) :=
  [0, 108, 144, 12, 28, 113, 31, 110, 12, 144, 108, 0, 0].getD i 0

/-- Four matching outer carry pairs with reduced fraction 2/3 and exact
    exponent four for the factor 3 of the multiplier minus one. -/
theorem depth_example :
    Columns 163 4182 11 (rev 11) depthDigits depthCarries ∧
    (∀ i, i ≤ 3 → depthCarries (11 - i) = depthCarries i) ∧
    depthCarries (11 - 4) ≠ depthCarries 4 ∧
    Nat.Coprime 2 3 ∧ depthCarries 1 * 3 = (163 - 1) * 2 ∧
    3 ^ 4 ∣ (163 - 1) ∧ ¬ 3 ^ 5 ∣ (163 - 1) ∧
    4 ^ 4 > 163 - 1 ∧ ¬ (163 + 1) ∣ 4182 := by
  refine ⟨⟨by decide, by decide, rfl, rev_inv 11, ?_, by decide, by decide,
    rfl, rfl, ?_⟩, ?_, by decide⟩
  all_goals apply checkRange; decide

def sixDigits (i : Nat) := [1, 0, 4, 5].getD i 0
def sixCarries (i : Nat) := [0, 4, 4, 0, 0].getD i 0

/-- The coprimality used in Holt's first preprint fails even for a
    symmetric palintiple with four digits, namely (5,4,0,1) in base 6. -/
theorem v1_coprime_counterexample :
    Columns 5 6 3 (rev 3) sixDigits sixCarries ∧
    Aligned 3 (rev 3) sixCarries ∧
    ¬ Nat.Coprime (Nat.gcd 6 (5 - 1)) ((5 - 1) / Nat.gcd 6 (5 - 1)) := by
  refine ⟨⟨by decide, by decide, rfl, rev_inv 3, ?_, by decide, by decide,
    rfl, rfl, ?_⟩, ?_, by decide⟩
  · apply checkRange; decide
  · apply checkRange; decide
  · unfold Aligned; apply checkRange; decide

/-- Arithmetic alone cannot combine the two divisibilities in the v1
    argument. The integer 2 here is a test value, with no carry claim. -/
theorem v1_product_counterexample :
    (5 - 1) ∣ 6 * 2 ∧ (5 + 1) ∣ 6 * 2 ∧ ¬ (5 ^ 2 - 1) ∣ 6 * 2 := by
  decide

end Palintiples
