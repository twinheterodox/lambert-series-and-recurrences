module

public import WeightedLucas.Shrink
public import WeightedLucas.Disk
public import WeightedLucas.Nonvanishing

@[expose] public section
noncomputable section
namespace WeightedLucas
open LambertAlgebraic (norm_base Growth exponent)
open Finset Filter Topology
variable {f g : ℕ → ℂ} {a b : ℝ} {z : ℂ}

def gain (z : ℂ) := (115552/99225 - 5/6 - 1/3)*Real.log ‖z‖

theorem gain_neg (hz : 1 < ‖z‖) : gain z < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos hz)

theorem small (hz : 1 < ‖z‖) : Growth (fun K ↦ auxiliary K z (Z z)) (gain z) := by
  obtain ⟨c,d,hc⟩ := cost_bound hz
  let A := 2 * budget z ^ 4
  have ha : 0 < A := by have := budget_ge z;unfold A;positivity
  have hp : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (norm_base hz))
  refine ⟨c,d+Real.log A + Real.log ‖z‖,fun K hK ↦ ?_⟩
  dsimp only
  rw [auxiliary_eq K hz,norm_mul]
  refine (mul_le_mul_of_nonneg_left (delta_shrink hz hK) (norm_nonneg _)).trans ?_
  have hm := norm_pos_iff.mpr (mult_ne hz K)
  change ‖multiplier K z‖ * (A^(K^2)*‖z⁻¹‖^(QCatalan.bK K)) ≤ _
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hm.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,norm_inv,Real.log_inv]
  push_cast
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hr := Real.log_pos hz
  unfold gain exponent
  linarith [hc K hK z rfl,mul_le_mul_of_nonneg_right (QCatalan.bK_cubic_bounds K).1 hr.le,
    mul_le_mul_of_nonneg_right (show (K:ℝ)^2/2+1 ≤ K^2 by nlinarith) hr.le]

theorem small_frequently (hz : 1 < ‖z‖) :
    ∃ᶠ K : ℕ in atTop, auxiliary K z (Z z) ≠ 0 := by
  apply (delta_frequently hz).mono
  intro K h
  rw [auxiliary_eq K hz]
  exact mul_ne_zero (mult_ne hz K) h

end WeightedLucas
