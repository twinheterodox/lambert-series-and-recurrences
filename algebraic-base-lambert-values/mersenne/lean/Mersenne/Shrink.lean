module

public import Mersenne.Circle

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open Polynomial Finset QZeta3
variable {z : ℂ} {K : ℕ}

def budget (z : ℂ) := max 1 (max (mass z) (max ((1-‖z⁻¹‖)⁻¹) (2/‖z⁻¹‖)))

theorem budget_ge (z : ℂ) : 1 ≤ budget z := le_max_left ..

theorem delta_shrink (hz : 1 < ‖z‖) (hK : 2 ≤ K) :
    ‖(Mix.Delta z K).eval (Z z)‖ ≤ (2 * budget z ^ 4)^(K^2) * ‖z⁻¹‖^(bK K) := by
  let B := budget z
  have h₁ : 1 ≤ B := budget_ge z
  have h₂ : mass z ≤ B := le_max_of_le_right (le_max_left ..)
  have h₃ : (1-‖z⁻¹‖)⁻¹ ≤ B := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have h₄ : 2/‖z⁻¹‖ ≤ B := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  have ht : (mass z * ((1-‖z⁻¹‖)⁻¹)^K)^K ≤ B^(2*K^2) := by
    have hp := inv_nonneg.mpr (sub_nonneg.mpr (inv_small hz).le)
    have hs : mass z * ((1-‖z⁻¹‖)⁻¹)^K ≤ B^(K+1) := by
      rw [pow_succ']
      exact mul_le_mul h₂ (pow_le_pow_left₀ hp h₃ _) (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (mul_nonneg (mass_nonneg _) (pow_nonneg hp _)) hs K).trans
      (by rw [← pow_mul];exact pow_le_pow_right₀ h₁ (by nlinarith))
  have hg : (2/‖z⁻¹‖)^(2*∑ j ∈ range K, j) ≤ B^(2*K^2) := by
    have he : ∑ j ∈ range K, j ≤ K^2 := by
      simpa [sq] using (sum_le_sum (s := range K) (g := fun _ ↦ K)
        (fun j hj ↦ (mem_range.mp hj).le))
    exact (pow_le_pow_left₀ (by positivity) h₄ _).trans (pow_le_pow_right₀ h₁ (by omega))
  have hmass := mass_nonneg z
  have hp := inv_nonneg.mpr (sub_nonneg.mpr (inv_small hz).le)
  refine (raw_bound hz K).trans ?_
  rw [← mul_assoc _ _ (‖z⁻¹‖^_),← mul_assoc,mul_pow 2,← pow_mul,
    show 4*K^2=2*K^2+2*K^2 by ring,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (fact_bound K)
    (mul_le_mul ht hg (by positivity) (by positivity)) (by positivity) (by positivity)) (by positivity)

end Mersenne
