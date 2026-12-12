import Palintiples.Statement

/-!
The first two column pairs determine the outer multiplier whenever the
inner carry block drops by one at both ends. No source word is needed.
-/

namespace Palintiples

private theorem residueBound {a N : Nat} (ha : 0 < a) (haN : a < N) :
    a * (N - a) < (N + 1) * (N - 1) := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (show N - a ≤ N - 1 by omega))
    ((Nat.mul_lt_mul_right (show 0 < N - 1 by omega)).mpr (by omega))

private theorem equalResidue {A D N : Nat} (ha : A < N) (hd : D < N)
    (hne : A ≠ D) (he : D * (N - D) = A * (N - A)) : N = A + D := by
  have ha' := Nat.sub_add_cancel (Nat.le_of_lt ha)
  have hd' := Nat.sub_add_cancel (Nat.le_of_lt hd)
  have eq : D * N + A * A = A * N + D * D := by grind
  by_cases h : D < A
  · have diff := Nat.sub_add_cancel (Nat.le_of_lt h)
    apply Nat.mul_left_cancel (show 0 < A - D by omega)
    grind
  · have diff := Nat.sub_add_cancel (show A ≤ D by omega)
    apply Nat.mul_left_cancel (show 0 < D - A by omega)
    grind

private theorem eliminate {N A D x y M u v : Nat}
    (hx : x + 1 = A) (hy : y + 1 = D) (hm : M + 1 = N * N)
    (ha : N - A + A = N) (hd : N - D + D = N)
    (he : A * (M * v + A + N * y) = (M * u + N * D) * (x + N * D)) :
    D * (N - D) + M * (A * v) = A * (N - A) + M * (u * (x + N * D) + D * D) := by
  have eq : M * (A * v) + A * A + N * D =
      M * u * (x + N * D) + N * N * (D * D) + N * A := by
    clear ha hd hm
    grind
  rw [← hm, Nat.add_mul M 1, Nat.one_mul] at eq
  clear he hx hy hm
  grind

/-- A boundary criterion for singly derived words in both orientations.
    The residues A(N-A) and D(N-D) agree modulo N²-1. Since both lie in
    the first residue interval, distinct endpoints must add to N. -/
theorem boundary {N B K A D : Nat} {d c : Nat → Nat}
    (P : Columns N B K (rev K) d c) (hk : 2 ≤ K) (ha : c 1 = A)
    (hd : c K = D) (hx : c 2 + 1 = A) (hy : c (K - 1) + 1 = D)
    (hne : A ≠ D) : N = A + D := by
  let M := (N + 1) * (N - 1)
  have aN : A < N := ha ▸ P.bound 1 (by omega)
  have dN : D < N := hd ▸ P.bound K (by omega)
  have first : M * d 0 + N * D = B * A := by
    simpa only [M, P.swap, P.start, P.stop, ha, hd, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add] using P.pair 0 (Nat.zero_le _)
  have second : M * d 1 + A + N * c (K - 1) = B * (c 2 + N * D) := by
    have e := P.pair 1 (by omega)
    unfold rev at e
    rw [show K - 1 + 1 = K by omega, ha, hd] at e
    exact e
  have mEq : M + 1 = N * N := by
    have h := Nat.sub_add_cancel (Nat.le_of_lt P.hn)
    unfold M
    grind
  have aEq := Nat.sub_add_cancel (Nat.le_of_lt aN)
  have dEq := Nat.sub_add_cancel (Nat.le_of_lt dN)
  have id : D * (N - D) + M * (A * d 1) =
      A * (N - A) + M * (d 0 * (c 2 + N * D) + D * D) := by
    have elim : A * (M * d 1 + A + N * c (K - 1)) =
        (M * d 0 + N * D) * (c 2 + N * D) := by
      rw [first, second]
      ac_rfl
    exact eliminate hx hy mEq aEq dEq elim
  have hmod := congrArg (fun t => t % M) id
  change (_ + M * _) % M = (_ + M * _) % M at hmod
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (residueBound (by omega) dN),
      Nat.mod_eq_of_lt (residueBound (by omega) aN)] at hmod
  exact equalResidue aN dN hne hmod

end Palintiples
