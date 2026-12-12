module

public import WeightedLucas.Basic
public import QCatalan.CyclotomicAuxGeneric
public import LambertAlgebraic.Series

@[expose] public section
noncomputable section
namespace WeightedLucas
open Polynomial QCatalan.Generic Finset
open LambertAlgebraic (norm_base inv_small)
variable {z : ℂ}

def Z (z : ℂ) := ∑' j, mu z j

theorem mu_eq (hz : 1 < ‖z‖) (j : ℕ) :
    mu z j = (j:ℂ) * (z⁻¹)^j / (1 + (z⁻¹)^(2*j)) := by
  have h := norm_base hz
  rw [mu,inv_pow,inv_pow,show 1+(z^(2*j))⁻¹ = (1+z^(2*j))/z^(2*j) by field_simp;ring,
    div_div_eq_mul_div,pow_mul' z 2 j]
  congr 1
  field_simp

theorem norm_mu_le (hz : 1 < ‖z‖) (j : ℕ) :
    ‖mu z j‖ ≤ (j:ℝ)^1 * ‖z⁻¹‖^j / (1-‖z⁻¹‖) := by
  by_cases hj : j = 0
  · simp [hj,mu]
  rw [mu_eq hz,norm_div,norm_mul,norm_pow,Complex.norm_natCast,pow_one]
  have hh := inv_small hz
  refine div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hh) ?_
  have ht := norm_sub_norm_le (1:ℂ) (-((z⁻¹)^(2*j)))
  rw [norm_one,norm_neg,norm_pow,sub_neg_eq_add] at ht
  exact le_trans (sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) hh.le (by omega)) _) ht

theorem mu_summable (hz : 1 < ‖z‖) : Summable (mu z) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖z⁻¹‖‖ < 1 by simpa using inv_small hz)).div_const (1-‖z⁻¹‖)
  exact Summable.of_norm_bounded hs (norm_mu_le hz)

theorem norm_summable (hz : 1 < ‖z‖) : Summable fun l ↦ ‖mu z l‖ := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖z⁻¹‖‖ < 1 by simpa using inv_small hz)).div_const (1-‖z⁻¹‖)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_mu_le hz) hs

theorem real_eq (b : ℝ) (hb : 1 < b) : Z (b:ℂ) = (beta b : ℂ) := by
  have hz : 1 < ‖(b:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos (show 0 < b by linarith)] using hb
  rw [Z,(mu_summable hz).tsum_eq_zero_add,show mu (b:ℂ) 0 = 0 by simp [mu],zero_add,beta,Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hp := norm_base hz
  simp only [mu,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,
    Complex.ofReal_pow,Complex.ofReal_inv,Nat.cast_add,Nat.cast_one,pow_mul' (b:ℂ) 2]
  rw [show (b:ℂ)^(n+1)+((b:ℂ)^(n+1))⁻¹ = (1+((b:ℂ)^(n+1))^2)/(b:ℂ)^(n+1) by field_simp;ring,
    div_div_eq_mul_div]

end WeightedLucas
