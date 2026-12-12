module

public import Mersenne.Integral
public import LambertHeight.Sharp
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace Mersenne
open Polynomial QZeta3.Mix
open LambertAlgebraic (norm_base clearing_ne)
variable {z : ℂ} {r : ℝ}

theorem mult_ne (hz : 1 < ‖z‖) (K : ℕ) : multiplier K z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (norm_base hz))
    (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (norm_base hz))))) (clearing_ne hz K)

theorem cost_bound (hr : 1 < r) :
    ∃ c : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖multiplier K z‖ ≤ (52/100-5/12)*(K:ℝ)^3*Real.log r+
        c*(K:ℝ)^2*Real.log K := by
  have hg : LambertHeight.gamma < 52/100 := by
    unfold LambertHeight.gamma
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d2]
  obtain ⟨c,h⟩ := LambertHeight.sharp_clearing hg hr
  refine ⟨c+10*Real.log r/Real.log 2, fun K hK z he ↦ ?_⟩
  have hz : 1 < ‖z‖ := he.symm ▸ hr
  have hl := Real.log_pos hr
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hk := Real.log_le_log (by norm_num) h2
  have hp : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : 10*(K:ℝ)^2 * Real.log r ≤ 10*Real.log r/Real.log 2*K^2*Real.log K := by
    calc
      _ = 10*Real.log r/Real.log 2*K^2*Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hc : Real.log ‖aeval z (cyclotomicClearing K)‖ ≤
      52/100*(K:ℝ)^3*Real.log r+c*(K:ℝ)^2*Real.log K := h K hK z he
  have hn := norm_base hz
  have hs : scale K z ≠ 0 := by unfold scale;positivity
  have hc₀ : aeval z (cyclotomicClearing K) ≠ 0 := clearing_ne hz K
  rw [multiplier,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hs)
    (norm_ne_zero_iff.mpr hc₀),scale,norm_mul,norm_pow,norm_pow,norm_inv,
    norm_pow,he,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_inv,Real.log_pow]
  linarith [mul_le_mul_of_nonneg_right (extraction K hK) hl.le]

end Mersenne
