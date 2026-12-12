module

public import LambertAlgebraic.Specialize

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial QZeta3.Generic Finset
variable {z : ℂ} {a : ℕ}

theorem inv_small (hz : 1 < ‖z‖) : ‖z⁻¹‖ < 1 := by
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz

theorem mu_eq (hz : 1 < ‖z‖) (j : ℕ) :
    mu z j = (j:ℂ)^2 * (z⁻¹)^j / (1 - (z⁻¹)^j) := by
  by_cases hj : j = 0
  · simp [mu,hj]
  rw [mu,ite_eq_right hj,inv_pow]
  have h := norm_base hz
  have he : 1 - (z ^ j)⁻¹ = (z^j-1)/z^j := by field_simp
  rw [he,div_div_eq_mul_div,mul_assoc]
  field_simp

theorem norm_mu_le (hz : 1 < ‖z‖) (j : ℕ) :
    ‖mu z j‖ ≤ (j:ℝ)^2 * ‖z⁻¹‖^j / (1-‖z⁻¹‖) := by
  by_cases hj : j = 0
  · simp [hj,mu]
  rw [mu_eq hz,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  have hh := inv_small hz
  refine div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hh) ?_
  have ht := norm_sub_norm_le (1:ℂ) ((z⁻¹)^j)
  rw [norm_one,norm_pow] at ht
  exact le_trans (sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) hh.le hj) _) ht

theorem mu_summable (hz : 1 < ‖z‖) : Summable (mu z) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖‖z⁻¹‖‖ < 1 by simpa using inv_small hz)).div_const (1-‖z⁻¹‖)
  exact Summable.of_norm_bounded hs (norm_mu_le hz)

theorem series_converges (hz : 1 < ‖z‖) :
    Summable (fun n : ℕ ↦ ((n:ℂ)+1)^2 / (z^(n+1)-1)) := by
  simpa [mu] using (summable_nat_add_iff 1).mpr (mu_summable hz)

theorem mu_sum (hz : 1 < ‖z‖) : ∑' j, mu z j = Z z := by
  rw [(mu_summable hz).tsum_eq_zero_add]
  simp [mu,Z]

end LambertAlgebraic
