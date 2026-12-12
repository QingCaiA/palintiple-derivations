import Palintiples.Statement

/-!
# Prescribing the carries of a cyclic permutiple

The question at the end of Holt, INTEGERS 24 (2024), A88 asks when the
digits of a given permutiple may serve as the carries of another one.
The final section of INTEGERS 25 (2025), A111 also asks about indefinite
continuation. We permit an arbitrary nonzero initial string, and use
the one-step cyclic permutation at every new level.

A seed of length k gives k+1 columns. Put c₀=0 before the seed digits,
repeat periodically, and put M=n^(k+1)-1. If Rᵢ is the base-n value of
the k+1 carries starting at cᵢ₊₁, then nRᵢ₊₁=Rᵢ+M cᵢ₊₁. For a new
base b, the output digit at i is cᵢ+(b-n)Rᵢ/M. No leading zeros occur
in either of the two new words, even if the seed has zero padding.
-/

namespace Palintiples.Cyclic

/-- The old word, with its units digit at index 0. -/
structure Seed where
  n : Nat
  len : Nat
  digit : Nat → Nat
  base : 1 < n
  valid : ∀ i, i < len → digit i < n
  nonzero : ∃ i, i < len ∧ 0 < digit i

/-- On k+1 places, the input at position i comes from output position i+1
with wraparound. -/
def rotate (k i : Nat) := (i+1) % (k+1)

theorem rotate_perm (k : Nat) :
    (∀ i, i ≤ k → rotate k i ≤ k) ∧
    (∀ i j, i ≤ k → j ≤ k → rotate k i = rotate k j → i = j) ∧
    (∀ j, j ≤ k → ∃ i, i ≤ k ∧ rotate k i = j) := by
  have step (i : Nat) (hi : i ≤ k) : rotate k i = if i = k then 0 else i+1 := by
    unfold rotate
    split
    · subst i; simp
    · exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun i hi => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)), ?_, ?_⟩
  · intro i j hi hj h
    rw [step i hi, step j hj] at h
    split at h <;> split at h <;> omega
  · intro j hj
    by_cases e : j = 0
    · exact ⟨k, Nat.le_refl _, by simp [rotate, e]⟩
    · exact ⟨j-1, by omega, by rw [step _ (by omega)]; split <;> omega⟩

variable (s : Seed)

def modulus := s.n ^ (s.len+1) - 1

/-- The prescribed incoming carries, continued periodically. -/
def prescribed (i : Nat) : Nat :=
  match i % (s.len+1) with
  | 0 => 0
  | j+1 => s.digit j

/-- The base, digit bounds, integer multiplication equality, and the
specified ordinary carries. Digit positivity is proved separately. -/
structure Derived (b : Nat) (d : Nat → Nat) : Prop where
  base : s.n < b
  valid : ∀ i, i ≤ s.len → d i < b
  eqn : value b d (s.len+1) =
    s.n * value b (fun i => d (rotate s.len i)) (s.len+1)
  given : ∀ i, i < s.len →
    carries s.n b (rotate s.len) d (i+1) = s.digit i

private def window (n : Nat) (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => c i + n * window n c (i+1) t

private theorem shiftWindow (n : Nat) (c : Nat → Nat) (i t : Nat) :
    n * window n c (i+1) t + c i = window n c i t + n^t * c (i+t) := by
  induction t generalizing i with
  | zero => simp [window]
  | succ t ih =>
    have h := congrArg (fun v => n * v) (ih (i+1))
    change n * (_ + _) = n * (_ + _) at h
    rw [window, window, Nat.pow_succ, show i+(t+1) = i+1+t by omega]
    grind

private theorem periodicWindow {L : Nat} (n : Nat) (c : Nat → Nat)
    (h : ∀ i, c (i+L) = c i) (i t : Nat) :
    window n c (i+L) t = window n c i t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [window, window, h, show i+L+1 = (i+1)+L by omega, ih]

private theorem c_period (i : Nat) :
    prescribed s (i+(s.len+1)) = prescribed s i := by
  unfold prescribed
  rw [Nat.add_mod_right]

private theorem c_zero : prescribed s 0 = 0 := by
  simp [prescribed]

private theorem c_next {i : Nat} (hi : i < s.len) :
    prescribed s (i+1) = s.digit i := by
  simp [prescribed, Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)]

private theorem c_bound (i : Nat) : prescribed s i < s.n := by
  have h := Nat.mod_lt i (Nat.succ_pos s.len)
  unfold prescribed
  cases e : i % (s.len+1) with
  | zero => exact Nat.zero_lt_of_lt s.base
  | succ j => exact s.valid j (by rw [e] at h; omega)

private def R (i : Nat) := window s.n (prescribed s) (i+1) (s.len+1)

private theorem r_period (i : Nat) : R s (i+(s.len+1)) = R s i := by
  unfold R
  rw [show i+(s.len+1)+1 = i+1+(s.len+1) by omega,
    periodicWindow _ _ (c_period s)]

private theorem r_zero_aux (i j : Nat) (h : i+j = s.len) :
    window s.n (prescribed s) (i+1) (j+1) =
      value s.n (fun t => s.digit (i+t)) j := by
  induction j generalizing i with
  | zero =>
    have hc := c_period s 0
    simp only [Nat.zero_add, c_zero] at hc
    rw [show i = s.len by omega]
    simp [window, value, hc]
  | succ j ih =>
    rw [window, c_next s (show i < s.len by omega), ih (i+1) (by omega), value]
    simp [Nat.add_assoc, Nat.add_comm 1]

private theorem r_zero : R s 0 = value s.n s.digit s.len := by
  simpa [R] using r_zero_aux s 0 s.len (by omega)

private theorem powEq : s.n^(s.len+1) = modulus s + 1 := by
  have := Nat.pow_pos (n:=s.len+1) (show 0 < s.n by have := s.base; omega)
  unfold modulus
  omega

private theorem r_shift (i : Nat) :
    s.n * R s (i+1) = R s i + modulus s * prescribed s (i+1) := by
  have h := shiftWindow s.n (prescribed s) (i+1) (s.len+1)
  rw [c_period, powEq, Nat.add_mul, Nat.one_mul] at h
  unfold R
  omega

private theorem valueBounds {n : Nat} (hn : 1 < n) (len : Nat) (x : Nat → Nat)
    (hv : ∀ i, i < len → x i < n) :
    value n x len < n^len ∧
      (∀ i, i < len → 0 < x i → 0 < value n x len) := by
  induction len generalizing x with
  | zero => simp [value]
  | succ j ih =>
    obtain ⟨hu,hl⟩ := ih (fun i => x (i+1)) (fun i hi => hv (i+1) (by omega))
    rw [value, Nat.pow_succ, Nat.mul_comm (n^j)]
    constructor
    · have h := Nat.mul_le_mul_left n hu
      rw [Nat.mul_succ] at h
      have := hv 0 (by omega)
      omega
    · intro i hi hi'
      cases i with
      | zero => omega
      | succ i =>
        have := Nat.mul_pos (show 0 < n by omega) (hl i (by omega) hi')
        omega

private theorem r_bounds (i : Nat) : 0 < R s i ∧ R s i < modulus s := by
  induction i with
  | zero =>
    obtain ⟨hu,hl⟩ := valueBounds s.base s.len s.digit s.valid
    obtain ⟨i,hi,he⟩ := s.nonzero
    have hl' := hl i hi he
    have bound := Nat.mul_le_mul_left (s.n^s.len) s.base
    have hm := powEq s
    rw [Nat.pow_succ] at hm
    rw [Nat.mul_succ, Nat.mul_one] at bound
    rw [r_zero]
    omega
  | succ i ih =>
    have h := r_shift s i
    constructor
    · apply Nat.pos_of_mul_pos_left (a:=s.n)
      omega
    · apply Nat.lt_of_mul_lt_mul_left (a:=s.n)
      have hc := Nat.mul_le_mul_left (modulus s) (c_bound s (i+1))
      rw [Nat.mul_succ, Nat.mul_comm (modulus s) s.n] at hc
      omega

private theorem mod_pos : 0 < modulus s :=
  Nat.lt_trans (r_bounds s 0).1 (r_bounds s 0).2

private theorem coprime : Nat.Coprime (modulus s) s.n := by
  let g := Nat.gcd (modulus s) s.n
  have hm : g ∣ modulus s := Nat.gcd_dvd_left _ _
  have hp : g ∣ modulus s + 1 := by
    rw [← powEq, Nat.pow_succ]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hm).mpr hp)

private theorem r_dvd {a : Nat} (hd : modulus s ∣ a * value s.n s.digit s.len)
    (i : Nat) : modulus s ∣ a * R s i := by
  induction i with
  | zero => rwa [r_zero]
  | succ i ih =>
    apply (coprime s).dvd_of_dvd_mul_left
    rw [Nat.mul_left_comm, r_shift, Nat.mul_add]
    exact Nat.dvd_add ih (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)

/-- Formula for the digits at any admissible base. -/
def output (b i : Nat) := prescribed s i + (b-s.n) * R s i / modulus s

private theorem outputScale {b : Nat}
    (hd : modulus s ∣ (b-s.n)*value s.n s.digit s.len) (i : Nat) :
    modulus s * output s b i =
      modulus s * prescribed s i + (b-s.n) * R s i := by
  rw [output, Nat.mul_add, Nat.mul_div_cancel' (r_dvd s hd i)]

private theorem outputRotate (b : Nat) {i : Nat} (hi : i ≤ s.len) :
    output s b (rotate s.len i) = output s b (i+1) := by
  by_cases he : i = s.len
  · subst i
    have h1 := c_period s 0
    have h2 := r_period s 0
    rw [Nat.zero_add] at h1 h2
    simp [rotate, output, h1, h2]
  · rw [rotate, Nat.mod_eq_of_lt (by omega)]

theorem outputBounds {b : Nat} (hb : s.n < b)
    (hd : modulus s ∣ (b-s.n)*value s.n s.digit s.len) (i : Nat) :
    0 < output s b i ∧ output s b i < b := by
  have hm := mod_pos s
  have hs := outputScale s hd i
  obtain ⟨hl,hu⟩ := r_bounds s i
  have ha : 0 < b-s.n := by omega
  have hpos := Nat.mul_pos ha hl
  have hlt := Nat.mul_lt_mul_of_pos_left hu ha
  have hc := Nat.mul_lt_mul_of_pos_left (c_bound s i) hm
  have e : modulus s * s.n + (b-s.n) * modulus s = modulus s * b := by
    rw [Nat.mul_comm (b-s.n), ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  constructor
  · exact Nat.pos_of_mul_pos_left (show 0 < modulus s * output s b i by omega)
  · exact Nat.lt_of_mul_lt_mul_left (show modulus s * output s b i < modulus s * b by omega)

private theorem outputColumn {b : Nat} (hb : s.n < b)
    (hd : modulus s ∣ (b-s.n)*value s.n s.digit s.len) (i : Nat) (hi : i ≤ s.len) :
    s.n * output s b (rotate s.len i) + prescribed s i =
      output s b i + b * prescribed s (i+1) := by
  apply Nat.mul_left_cancel (mod_pos s)
  rw [outputRotate s b hi, Nat.mul_add, Nat.mul_left_comm (modulus s) s.n,
    outputScale s hd, Nat.mul_add (modulus s) (output s b i), outputScale s hd]
  have hv := congrArg (fun x => (b-s.n)*x) (r_shift s i)
  have he : s.n + (b-s.n) = b := by omega
  grind

/-- Sufficiency uses ordinary positional values and the canonical carry
function, in addition to checking the local column equations. -/
theorem construct {b : Nat} (hb : s.n < b)
    (hd : modulus s ∣ (b-s.n)*value s.n s.digit s.len) :
    Derived s b (output s b) := by
  let x := fun i => output s b (rotate s.len i)
  have hv : ∀ i, i ≤ s.len → output s b i < b := fun i _ => (outputBounds s hb hd i).2
  have hx : ∀ i, i ≤ s.len → x i < b :=
    fun i hi => hv _ ((rotate_perm _).1 i hi)
  have hf : prescribed s (s.len+1) = 0 := by
    simpa [c_zero] using c_period s 0
  refine ⟨hb, hv, ?_, ?_⟩
  · exact (value_iff_columns s.base hb hx hv).mpr
      ⟨prescribed s, c_zero s, hf, outputColumn s hb hd⟩
  · intro i hi
    have h := carry_eq (n:=s.n) (x:=x) (Nat.zero_lt_of_lt hb) hv
      (c_zero s) (outputColumn s hb hd) (i+1) (by omega)
    exact h.symm.trans (c_next s hi)

private theorem canonicalBase : s.n < s.n + modulus s := Nat.lt_add_of_pos_right (mod_pos s)

private theorem canonicalDvd :
    modulus s ∣ (s.n + modulus s - s.n) * value s.n s.digit s.len := by
  rw [Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_right _ _

/-- A uniform choice of next base uses only the old base and length. -/
def nextSeed : Seed where
  n := s.n + modulus s
  len := s.len+1
  digit := output s (s.n + modulus s)
  base := Nat.lt_trans s.base (canonicalBase s)
  valid := fun i _ => (outputBounds s (canonicalBase s) (canonicalDvd s) i).2
  nonzero := ⟨0, Nat.zero_lt_succ _, (outputBounds s (canonicalBase s) (canonicalDvd s) 0).1⟩

/-- Every seed has a derived word. Each digit in the new word is positive. -/
theorem derive :
    (nextSeed s).len = s.len+1 ∧ (nextSeed s).n = s.n + modulus s ∧
    Derived s (nextSeed s).n (nextSeed s).digit ∧
    ∀ i, i < (nextSeed s).len → 0 < (nextSeed s).digit i :=
  ⟨rfl, rfl, construct s (canonicalBase s) (canonicalDvd s),
    fun i _ => (outputBounds s (canonicalBase s) (canonicalDvd s) i).1⟩

/-- A single infinite sequence witnesses all stages, with no choice of a
new starting string when the requested depth changes. -/
theorem indefinite :
    ∃ w : Nat → Seed, w 0 = s ∧ ∀ j,
      (w (j+1)).len = (w j).len+1 ∧ (w (j+1)).n = (w j).n + modulus (w j) ∧
      Derived (w j) (w (j+1)).n (w (j+1)).digit ∧
      ∀ i, i < (w (j+1)).len → 0 < (w (j+1)).digit i := by
  let w : Nat → Seed := Nat.rec s (fun _ t => nextSeed t)
  exact ⟨w, rfl, fun j => derive (w j)⟩

private theorem weightedColumns {n b : Nat} (d c : Nat → Nat)
    (h : ∀ i, n * d (i+1) + c i = d i + b * c (i+1)) (i t : Nat) :
    n^t * d (i+t) + window n c i t = d i + b * window n c (i+1) t := by
  induction t generalizing i with
  | zero => simp [window]
  | succ t ih =>
    have e := congrArg (fun v => n * v) (ih (i+1))
    have step := h i
    rw [Nat.pow_succ, show i+(t+1) = i+1+t by omega, window, window]
    grind

private theorem c_mod (i : Nat) : prescribed s (i % (s.len+1)) = prescribed s i := by
  unfold prescribed
  rw [Nat.mod_mod]

variable {s} {b : Nat} {d : Nat → Nat}

private theorem derivedCols (h : Derived s b d) :
    ∀ i, s.n * d ((i+1) % (s.len+1)) + prescribed s i =
        d (i % (s.len+1)) + b * prescribed s (i+1) := by
  let x := fun j => d (rotate s.len j)
  have hx : ∀ i, i ≤ s.len → x i < b :=
    fun i hi => h.valid _ ((rotate_perm s.len).1 i hi)
  obtain ⟨c, hzero, hend, hcol⟩ := (value_iff_columns s.base h.base hx h.valid).mp h.eqn
  have hc : ∀ i, i ≤ s.len+1 → c i = prescribed s i := by
    intro i hi
    by_cases he : i = s.len+1
    · subst i
      simpa [c_zero, hend] using (c_period s 0).symm
    cases i with
    | zero => exact hzero.trans (c_zero s).symm
    | succ j =>
      have hcan := carry_eq (n:=s.n) (x:=x) (Nat.zero_lt_of_lt h.base) h.valid hzero hcol _ hi
      have hj : j < s.len := by omega
      exact hcan.trans ((h.given j hj).trans (c_next s hj).symm)
  intro i
  have hi := Nat.mod_lt i (Nat.succ_pos s.len)
  have hstep := hcol _ (Nat.le_of_lt_succ hi)
  rw [hc _ (by omega), hc _ (by omega), c_mod, ← c_mod s (i%(s.len+1)+1),
      Nat.mod_add_mod, c_mod] at hstep
  unfold x rotate at hstep
  rwa [Nat.mod_add_mod] at hstep

private theorem forcedScale (h : Derived s b d) (i : Nat) :
    modulus s * d (i % (s.len+1)) =
      modulus s * prescribed s i + (b-s.n) * R s i := by
  have w := weightedColumns (n:=s.n) (b:=b) (fun j => d (j % (s.len+1)))
    (prescribed s) (derivedCols h) i (s.len+1)
  have r := shiftWindow s.n (prescribed s) i (s.len+1)
  rw [Nat.add_mod_right, powEq] at w
  rw [c_period, powEq] at r
  have he : s.n + (b-s.n) = b := Nat.add_sub_of_le (Nat.le_of_lt h.base)
  unfold R
  grind

/-- In the prescribed cyclic order, the base must satisfy the divisibility
test. This implication does not assume that all output digits are positive. -/
theorem necessary (h : Derived s b d) :
    modulus s ∣ (b-s.n) * value s.n s.digit s.len := by
  have e := forcedScale h 0
  rw [c_zero, r_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_mod] at e
  exact ⟨d 0, e.symm⟩

/-- The formula gives every output digit on the represented positions. -/
theorem unique (h : Derived s b d) (i : Nat) (hi : i ≤ s.len) :
    d i = output s b i := by
  have e := forcedScale h i
  rw [Nat.mod_eq_of_lt (show i < s.len+1 by omega)] at e
  exact Nat.mul_left_cancel (mod_pos s) (e.trans (outputScale s (necessary h) i).symm)

/-- Exact admissibility in a fixed new base for the specified rotation. -/
theorem criterion (s : Seed) (b : Nat) :
    (∃ d, Derived s b d) ↔
      s.n < b ∧ modulus s ∣ (b-s.n) * value s.n s.digit s.len := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨h.base, necessary h⟩
  · rintro ⟨hb,hd⟩
    exact ⟨output s b, construct s hb hd⟩

/-- Spacing of all admissible new bases. -/
def spacing (s : Seed) := modulus s / Nat.gcd (modulus s) (value s.n s.digit s.len)

private theorem spacingDvd (s : Seed) (a : Nat) :
    modulus s ∣ a * value s.n s.digit s.len ↔ spacing s ∣ a := by
  let m := modulus s
  let v := value s.n s.digit s.len
  let g := Nat.gcd m v
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left m v) (mod_pos s)
  have hh : Nat.Coprime (m/g) (v/g) := Nat.coprime_div_gcd_div_gcd hg
  have hm : g * (m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m v)
  have hv : g * (v/g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right m v)
  change m ∣ a * v ↔ m / g ∣ a
  have h : m ∣ a*v ↔ m/g ∣ a*(v/g) := by
    have e : g * (m/g) ∣ g * (a*(v/g)) ↔ m/g ∣ a*(v/g) :=
      ⟨Nat.dvd_of_mul_dvd_mul_left hg, Nat.mul_dvd_mul_left _⟩
    rw [hm, Nat.mul_left_comm g a, hv] at e
    exact e
  exact h.trans ⟨hh.dvd_of_dvd_mul_right, fun ha => Nat.dvd_mul_right_of_dvd ha _⟩

/-- For this rotation the bases form an arithmetic progression above n. -/
theorem bases (s : Seed) (b : Nat) :
    (∃ d, Derived s b d) ↔ s.n < b ∧ spacing s ∣ b-s.n := by
  rw [criterion, spacingDvd]

/-- The least admissible base for the chosen cyclic shift. -/
theorem leastBase (s : Seed) :
    (∃ d, Derived s (s.n + spacing s) d) ∧
    ∀ b d, Derived s b d → s.n + spacing s ≤ b := by
  have hp : 0 < spacing s := by
    have h := (spacingDvd s (modulus s)).mp (Nat.dvd_mul_right _ _)
    exact Nat.pos_of_dvd_of_pos h (mod_pos s)
  constructor
  · rw [bases, Nat.add_sub_cancel_left]
    exact ⟨by omega, Nat.dvd_refl _⟩
  · intro b d h
    obtain ⟨hl,hd⟩ := (bases s b).mp ⟨d,h⟩
    have := Nat.le_of_dvd (show 0 < b-s.n by omega) hd
    omega

/-- Every valid realization has no zero digits, including the leading
digits of the product and its rotation. -/
theorem allPositive (h : Derived s b d) (i : Nat) (hi : i ≤ s.len) :
    0 < d i := by
  rw [unique h i hi]
  exact (outputBounds s h.base (necessary h) i).1

end Palintiples.Cyclic
