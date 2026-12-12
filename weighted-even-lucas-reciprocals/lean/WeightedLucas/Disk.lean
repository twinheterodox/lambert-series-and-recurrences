module

public import WeightedLucas.Circle
public import WeightedLucas.Cost
public import LambertAlgebraic.Growth
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
namespace WeightedLucas
open Polynomial Finset
variable {z : ℂ} {K : ℕ} {r : ℝ}

open LambertAlgebraic (Growth exponent)

theorem diff_auxiliary (K : ℕ) (y : ℂ) :
    Differentiable ℂ (fun z : ℂ ↦ auxiliary K z y) := by
  unfold auxiliary
  exact Differentiable.fun_sum fun j _ ↦ (integralCoeff K j).differentiable_aeval.mul_const _

theorem disk_bound (hr : 1 < r) (hz : ‖z‖ ≤ 1) (y : ℂ) :
    Growth (fun K ↦ auxiliary K z y) ((115552/99225-5/6+6)*Real.log r) := by
  obtain ⟨c,d,hc⟩ := cost_bound hr
  let A := 2*(circleBase r y)^2
  have ha : 0 < A := by have := circleBase_ge r y;unfold A;positivity
  have hp : 0 < r := zero_lt_one.trans hr
  refine ⟨c,d+Real.log A,fun K hK ↦ ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w ↦ auxiliary K w y)
    (Metric.isBounded_ball (x := (0:ℂ)) (r := r))
    (diff_auxiliary K y).differentiableOn.diffContOnCl ?_ (subset_closure ?_)
  · intro w hw
    rw [frontier_ball (0:ℂ) hp.ne',Metric.mem_sphere,dist_zero_right] at hw
    have hw' : 1 < ‖w‖ := hw.symm ▸ hr
    rw [auxiliary_eq K hw',norm_mul]
    have hd : ‖(QCatalan.Generic.Delta w K).eval y‖ ≤ A^(K^2)*r^(6*K^3) := by
      simpa only [hw,A] using delta_circle hw' hK y
    refine (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_
    have hm := norm_pos_iff.mpr (mult_ne hw' K)
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hm.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    unfold exponent
    linarith [hc K hK w hw]
  · rw [Metric.mem_ball,dist_zero_right];exact hz.trans_lt hr

end WeightedLucas
