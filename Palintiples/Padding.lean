import Palintiples.Statement

/-!
Holt, INTEGERS 16 (2016), A27, §§2 and 7. We take higher derivations
to mean the same contiguous carry block with extra zero padding. We allow
padding on either side and do not require an ordering of the two bases.
-/

namespace Palintiples

variable {n b k N B K s t : Nat} {d e c : Nat → Nat}

/-- The carry leaving the units column of a palintiple is positive. -/
theorem Columns.units_carry_pos (P : Columns N B K (rev K) e c) : 0 < c 1 := by
  have eq := P.pair 0 (Nat.zero_le _)
  simp only [P.swap, P.start, P.stop, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at eq
  have hm := Nat.mul_pos (Nat.succ_pos N) (show 0 < N - 1 by have := P.hn; omega)
  have hp := Nat.mul_pos hm P.units
  apply Nat.pos_of_mul_pos_left (a := B)
  rw [← eq]
  exact Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)

/-- Two consecutive zero carries immediately below the final overflow
    are impossible, even without any underlying source word. -/
theorem Columns.no_two_high_zeros (P : Columns N B K (rev K) e c) :
    ¬ (c K = 0 ∧ c (K - 1) = 0) := by
  rintro ⟨last, penult⟩
  have ha := P.units_carry_pos
  have hk : 1 ≤ K := by
    have := P.stop
    by_cases hz : K = 0
    · simp [hz] at this
      omega
    omega
  let M := (N + 1) * (N - 1)
  have outer : M * e 0 = B * c 1 := by
    simpa only [M, P.swap, P.start, P.stop, last, Nat.mul_zero, Nat.add_zero] using
      P.pair 0 (Nat.zero_le _)
  have next : M * e 1 + c 1 = B * c 2 := by
    have h := P.pair 1 hk
    unfold rev at h
    rw [show K - 1 + 1 = K by omega, last, penult] at h
    simpa only [M, Nat.mul_zero, Nat.add_zero] using h
  have hd : M ∣ c 1 * c 1 := by
    apply (Nat.dvd_add_right (Nat.dvd_mul_right M (e 1 * c 1))).mp
    rw [← Nat.mul_assoc, ← Nat.add_mul, next, Nat.mul_right_comm B,
      ← outer, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have lt : c 1 * c 1 < M := by
    have hc := P.bound 1 (by omega)
    have le : c 1 ≤ N - 1 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le)
      ((Nat.mul_lt_mul_right (show 0 < N - 1 by omega)).mpr (by omega))
  exact Nat.not_le_of_gt lt (Nat.le_of_dvd (Nat.mul_pos ha ha) hd)

/-- Index zero is the required incoming zero, and index K + 1 is the
    required final zero. The source occupies indices s + 1 through s + k + 1.
    The other entries are all zero. Thus s counts extra low-end zeroes. -/
structure CarryBlock (k K s : Nat) (d c : Nat → Nat) : Prop where
  fits : s + k + 1 ≤ K
  low : ∀ i, i ≤ s → c i = 0
  block : ∀ i, i ≤ k → c (s + 1 + i) = d i
  high : ∀ i, s + 1 + k < i → i ≤ K + 1 → c i = 0

/-- The only possible placements have no low-end padding, and at most
    one high-end padding zero. The block may be any digit string. -/
theorem padding_bound (V : Palintiple N B K e)
    (h : CarryBlock k K s d (carries N B (rev K) e)) :
    s = 0 ∧ (K = k + 1 ∨ K = k + 2) := by
  have hs : s = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    exact Nat.ne_of_gt V.columns.units_carry_pos (h.low 1 hp)
  refine ⟨hs, ?_⟩
  have := h.fits
  by_cases hK : k + 3 ≤ K
  · exact False.elim (V.columns.no_two_high_zeros
      ⟨h.high K (by omega) (by omega), h.high (K - 1) (by omega) (by omega)⟩)
  omega

/-- The t-th padded derivation has t more digits than the source.
    At s = 0, t = 1 and t = 2 give Holt's Cases 1 and 2, respectively. -/
def PaddedDerivation (n b k N B s t : Nat) (d e : Nat → Nat) : Prop :=
  Palintiple n b k d ∧ Palintiple N B (k + t) e ∧
    CarryBlock k (k + t) s d (carries N B (rev (k + t)) e)

/-- The same placement for the reversed source, as in Holt's §5. -/
def ReversePaddedDerivation (n b k N B s t : Nat) (d e : Nat → Nat) : Prop :=
  Palintiple n b k d ∧ Palintiple N B (k + t) e ∧
    CarryBlock k (k + t) s (fun i => d (k - i)) (carries N B (rev (k + t)) e)

theorem no_higher_derivation (ht : 3 ≤ t) :
    ¬ PaddedDerivation n b k N B s t d e := by
  rintro ⟨_, V, h⟩
  have := (padding_bound V h).2
  omega

theorem no_higher_reverse_derivation (ht : 3 ≤ t) :
    ¬ ReversePaddedDerivation n b k N B s t d e := by
  rintro ⟨_, V, h⟩
  have := (padding_bound V h).2
  omega

end Palintiples
