module

public import LambertAlgebraic.Cyclo

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial Finset QZeta3 QZeta3.Generic
variable {z : ℂ} {r : ℝ}

theorem clearing_ne (hz : 1 < ‖z‖) (K : ℕ) :
    aeval z (cyclotomicClearing K) ≠ 0 := by
  simp only [cyclotomicClearing,map_prod,map_pow]
  exact prod_ne_zero_iff.mpr fun d hd ↦ pow_ne_zero _ (phi_ne hz d (mem_Icc.mp hd).1)

theorem mult_ne (hz : 1 < ‖z‖) (K : ℕ) : multiplier K z ≠ 0 :=
  div_ne_zero (clearing_ne hz K) (pow_ne_zero _ (norm_base hz))

theorem log_clearing (hz : 1 < ‖z‖) (K : ℕ) :
    Real.log ‖aeval z (cyclotomicClearing K)‖ =
      ∑ d ∈ Icc 1 K, (cApp K d:ℝ)*Real.log ‖phi z d‖ := by
  simp only [cyclotomicClearing,map_prod,map_pow,norm_prod,norm_pow]
  change Real.log (∏ x ∈ Icc 1 K, ‖phi z x‖ ^ cApp K x) = _
  rw [Real.log_prod (s := Icc 1 K) (f := fun d ↦ ‖phi z d‖ ^ cApp K d) (fun d hd ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr
    (phi_ne hz d (mem_Icc.mp hd).1)))]
  exact sum_congr rfl fun _ _ ↦ Real.log_pow ..

theorem clearing_bound (hr : 1 < r) :
    ∃ c : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖aeval z (cyclotomicClearing K)‖ ≤
        107/192*(K : ℝ)^3*Real.log r+c*(K : ℝ)^2*Real.log K := by
  obtain ⟨c₁, h₁⟩ := sum_cApp_totient_rational_asymptotic
  obtain ⟨c₂, h₂⟩ := sum_cApp_le
  let t := ((1-r⁻¹)⁻¹)^2
  have ht : 0 ≤ t := sq_nonneg _
  refine ⟨c₁ * Real.log r + t * c₂, fun K hK z he ↦ ?_⟩
  have hz : 1 < ‖z‖ := he.symm ▸ hr
  rw [log_clearing hz K]
  calc ∑ d ∈ Icc 1 K, (cApp K d : ℝ) * Real.log ‖phi z d‖
      ≤ ∑ d ∈ Icc 1 K, (cApp K d : ℝ) * ((Nat.totient d : ℝ) * Real.log r + t) := by
        refine sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [norm_inv,he,t] using phi_bound hz d (mem_Icc.mp hd).1
    _ = Real.log r * (∑ d ∈ Icc 1 K, (cApp K d : ℝ) * (Nat.totient d : ℝ)) +
          t * (∑ d ∈ Icc 1 K, (cApp K d : ℝ)) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun d _ ↦ by ring
    _ ≤ Real.log r * (107/192*(K : ℝ)^3+c₁*(K : ℝ)^2*Real.log K) +
          t * (c₂ * (K : ℝ) ^ 2 * Real.log K) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ K hK) (Real.log_pos hr).le)
          (mul_le_mul_of_nonneg_left (h₂ K hK) ht)
    _ = _ := by ring

theorem cost_bound (hr : 1 < r) :
    ∃ c : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖multiplier K z‖ ≤ (107/192-1/2)*(K:ℝ)^3*Real.log r+
        c*(K:ℝ)^2*Real.log K := by
  obtain ⟨c,h⟩ := clearing_bound hr
  refine ⟨c+Real.log r/Real.log 2, fun K hK z he ↦ ?_⟩
  have hz : 1 < ‖z‖ := he.symm ▸ hr
  rw [multiplier,norm_div,Real.log_div (norm_ne_zero_iff.mpr (clearing_ne hz _))
    (norm_ne_zero_iff.mpr (pow_ne_zero _ (norm_base hz))),norm_pow,he,Real.log_pow,eK_cast (by omega)]
  have hl := Real.log_pos hr
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hk := Real.log_le_log (by norm_num) h2
  have hb : (K:ℝ)/2 * Real.log r ≤ Real.log r/Real.log 2*K^2*Real.log K := by
    have hp : 0 < Real.log 2 := Real.log_pos one_lt_two
    calc
      _ ≤ (K:ℝ)^2 * Real.log r := mul_le_mul_of_nonneg_right (by nlinarith) hl.le
      _ = Real.log r/Real.log 2*K^2*Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  linarith [h K hK z he]

end LambertAlgebraic
