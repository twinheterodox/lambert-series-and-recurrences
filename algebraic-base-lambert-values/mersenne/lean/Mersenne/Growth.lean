module

public import Mersenne.Shrink
public import Mersenne.Disk
public import Mersenne.Nonvanishing

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
variable [QZeta3.Mix.Weights]
open Finset Filter Topology
open LambertAlgebraic (Growth exponent norm_base)
variable {f g : ℕ → ℂ} {a b : ℝ} {z : ℂ}

def gain (z : ℂ) := (52/100 - 5/12 - 1/9)*Real.log ‖z‖

theorem gain_neg (hz : 1 < ‖z‖) : gain z < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos hz)

theorem small (hz : 1 < ‖z‖) : Growth (fun K ↦ auxiliary K z (Z z)) (gain z) := by
  obtain ⟨c,hc⟩ := cost_bound hz
  let A := 2 * budget z ^ 4
  have ha : 0 < A := by have := budget_ge z;unfold A;positivity
  have hp : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (norm_base hz))
  refine ⟨c,Real.log A + Real.log ‖z‖,fun K hK ↦ ?_⟩
  dsimp only
  rw [auxiliary_eq K hz,norm_mul]
  refine (mul_le_mul_of_nonneg_left (delta_shrink hz hK) (norm_nonneg _)).trans ?_
  have hm := norm_pos_iff.mpr (mult_ne hz K)
  change ‖multiplier K z‖ * (A^(K^2)*‖z⁻¹‖^(QZeta3.bK K)) ≤ _
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hm.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,norm_inv,Real.log_inv]
  push_cast
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hr := Real.log_pos hz
  unfold gain exponent
  linarith [hc K hK z rfl,mul_le_mul_of_nonneg_right (QZeta3.bK_ge K) hr.le,
    mul_le_mul_of_nonneg_right (show (K:ℝ)/9 ≤ K^2 by nlinarith) hr.le]

theorem small_frequently (hz : 1 < ‖z‖) (ha : Active z) :
    ∃ᶠ K : ℕ in atTop, auxiliary K z (Z z) ≠ 0 := by
  apply (delta_frequently hz ha).mono
  intro K h
  rw [auxiliary_eq K hz]
  exact mul_ne_zero (mult_ne hz K) h

end Mersenne
