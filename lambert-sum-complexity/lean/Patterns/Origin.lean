module
public import Patterns.Slow

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT

structure Origin (a L H W r : ℕ) : Prop where
  pos : 0 < W
  exact : Nat.gcd (r+L) W = a
  spare : ∀ j ≤ H, Spare W (Nat.gcd (r+j) W)
  growth : ∀ j, Nat.gcd (r+j) W ≤ (j+1)*(j+2)

theorem origin (ha : 0 < a) {d : ℕ} (h : L+1 = a*(1+a*d)) (Z H : ℕ) :
    ∃ W r, Origin a L H W r ∧ ∀ p : ℕ, Nat.Prime p → p ≤ Z → p ∣ W := by
  let x := 1+a*d
  let U := (Icc 1 Z).filter fun p => Nat.Prime p ∧ ¬p ∣ x
  let V := a * ∏ p ∈ U, p
  let e := H+3
  have he : 0 < e := by unfold e; omega
  have hx : 0 < x := Nat.add_pos_left one_pos _
  have hv : 0 < V := Nat.mul_pos ha (prod_pos fun _ hp => (mem_filter.mp hp).2.1.pos)
  have hc : Nat.Coprime V x := by
    apply Nat.Coprime.mul_left
    · unfold x
      rw [mul_comm a d,Nat.coprime_add_mul_right_right]; exact Nat.coprime_one_right _
    · exact Nat.Coprime.prod_left fun p hp =>
        (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
  have hw := (hc.pow_left e).pow_right e
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hw 1 2
  have eq (j : ℕ) : Nat.gcd (r+j) (V^e*x^e) =
      Nat.gcd (j+1) (V^e) * Nat.gcd (j+2) (x^e) := by
    rw [hw.gcd_mul,(hr.add_right j).gcd_eq,(hr'.add_right j).gcd_eq,
      add_comm (1:ℕ) j,add_comm (2:ℕ) j]
  refine ⟨V^e*x^e,r,⟨by positivity,?_,?_,?_⟩,?_⟩
  · have hd : a ∣ V^e := (dvd_mul_right _ _).trans (dvd_pow_self _ he.ne')
    have h1 : Nat.Coprime (L+2) (x^e) := by
      change Nat.Coprime (L+1+1) (x^e)
      rw [h]
      apply Nat.Coprime.pow_right
      rw [add_comm,Nat.coprime_comm,Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    rw [eq,h,h1.gcd_eq_one,mul_one,mul_comm a,(hc.symm.pow_right e).gcd_mul_left_cancel,
      Nat.gcd_eq_left hd]
  · intro j hj
    have h2 : j+2 < 2^e := lt_trans (by unfold e; omega) Nat.lt_two_pow_self
    rw [eq]
    exact (Spare.power (Nat.gcd_dvd_right _ _) ((Nat.gcd_le_left _ (by omega : 0 < j+1)).trans_lt
      (by omega)) hv).mul
      (Spare.power (Nat.gcd_dvd_right _ _) ((Nat.gcd_le_left _ (by omega : 0 < j+2)).trans_lt h2) hx)
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  · intro j
    rw [eq]
    exact Nat.mul_le_mul (Nat.gcd_le_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
  · intro p hp hz
    by_cases hd : p ∣ x
    · exact (hd.trans (dvd_pow_self _ he.ne')).trans (dvd_mul_left _ _)
    have hu : p ∈ U := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hz⟩,hp,hd⟩
    have hd' : p ∣ V := (dvd_prod_of_mem (fun p : ℕ => p) hu).trans (dvd_mul_left _ _)
    exact (hd'.trans (dvd_pow_self _ he.ne')).trans (dvd_mul_right _ _)

end Signal

end Patterns
