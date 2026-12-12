import Palintiples.Statement
import Palintiples.Realize

namespace Palintiples

/-- Existence ranges over all lengths and endpoint-swapping involutions,
keeping the base and multiplier fixed. -/
def Occurs (n b v : Nat) : Prop :=
  ∃ k p d, ProductWord n b k p d ∧ ∃ i, i ≤ k ∧ carries n b p d i = v

variable {n q z : Nat}

/-- A single word contains all the indicated carries simultaneously. -/
theorem simultaneous (hn : 1 < n) (hq : 0 < q) (hz : 1 ≤ z)
    (hd : z ∣ n-1) (hcop : Nat.Coprime z q) :
    ∃ k p d, (if z = 1 then k = 3 else k = 3*(z-1)+1) ∧
      ProductWord n ((n+1)*q) k p d ∧
      ∀ v, v ≤ n-1 → (n-1)/z ∣ v →
        ∃ i, i ≤ k ∧ carries n ((n+1)*q) p d i = v := by
  obtain ⟨k,p,d,c,hk,P,h⟩ := realize hn hq hz hd hcop
  refine ⟨k,p,d,hk,P.word, fun v hv hdv => ?_⟩
  obtain ⟨i,hi,he⟩ := h v hv hdv
  exact ⟨i,hi,(P.canonical i (by omega)).symm.trans he⟩

theorem spectrum (hn : 1 < n) (hq : 0 < q) (v : Nat) :
    Occurs n ((n+1)*q) v ↔
      v ≤ n-1 ∧ ∃ z, z ∣ n-1 ∧ Nat.Coprime z q ∧ (n-1)/z ∣ v := by
  constructor
  · rintro ⟨k,p,d,W,i,hi,rfl⟩
    have P := W.columns
    obtain ⟨t,z,_,hz,e,hcop,h⟩ := P.primitive (q:=q) rfl
    have := P.bound i (by omega)
    refine ⟨by omega,z,⟨t,by rw [e,Nat.mul_comm]⟩,hcop,?_⟩
    rw [e, Nat.mul_div_cancel _ hz]
    exact h i (by omega)
  · rintro ⟨hv,z,hd,hcop,hdv⟩
    have hz := Nat.pos_of_dvd_of_pos hd (show 0 < n-1 by omega)
    obtain ⟨k,p,d,_,W,h⟩ := simultaneous hn hq hz hd hcop
    exact ⟨k,p,d,W,h v hv hdv⟩

/-- Exact boundary for universally binary carries among these involutions. -/
theorem universal_binary (hn : 1 < n) (hq : 0 < q) :
    (∀ k p d, ProductWord n ((n+1)*q) k p d →
      Binary n k (carries n ((n+1)*q) p d)) ↔
    ∀ z, z ∣ n-1 → Nat.Coprime z q → z = 1 := by
  constructor
  · intro allWords z hd hcop
    have hm : 0 < n-1 := by omega
    have hz := Nat.pos_of_dvd_of_pos hd hm
    let t := (n-1)/z
    have e : t*z = n-1 := Nat.div_mul_cancel hd
    have ht := Nat.pos_of_mul_pos_right (show 0 < t*z by omega)
    have hle : t ≤ n-1 := e ▸ Nat.le_mul_of_pos_right t hz
    obtain ⟨k,p,d,W,i,hi,h⟩ := (spectrum hn hq t).mpr
      ⟨hle,z,hd,hcop,Nat.dvd_refl _⟩
    have hb := allWords k p d W i hi
    rw [h] at hb
    apply Nat.mul_left_cancel ht
    rw [Nat.mul_one]
    omega
  · intro h k p d W i hi
    obtain ⟨hv,z,hd,hcop,hdv⟩ := (spectrum hn hq _).mp ⟨k,p,d,W,i,hi,rfl⟩
    rw [h z hd hcop,Nat.div_one] at hdv
    by_cases he : carries n ((n+1)*q) p d i = 0
    · exact Or.inl he
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hdv
      omega

end Palintiples
