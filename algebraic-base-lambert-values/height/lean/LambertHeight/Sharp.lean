module

public import LambertHeight.Cost
public import LambertHeight.Polynomial
public import LambertAlgebraic.Growth

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset LambertAlgebraic QZeta3 QZeta3.Generic
variable {z : ℂ} {r a : ℝ}

theorem degree_bound (K : ℕ) : ((cyclotomicClearing K).natDegree:ℝ) ≤ cubic K := by
  unfold cyclotomicClearing
  apply le_trans (Nat.cast_le.mpr (natDegree_prod_le _ _))
  simp only [Nat.cast_sum,natDegree_pow,natDegree_cyclotomic,Nat.cast_mul,cubic]
  exact le_rfl

theorem sharp_clearing (hsharp : gamma < a) (hr : 1 < r) :
    ∃ c : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖aeval z (cyclotomicClearing K)‖ ≤
        a*(K : ℝ)^3*Real.log r+c*(K : ℝ)^2*Real.log K := by
  obtain ⟨c₁, _, h₁⟩ := sharp hsharp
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
    _ ≤ Real.log r * (a*(K : ℝ)^3+c₁*(K : ℝ)^2*Real.log K) +
          t * (c₂ * (K : ℝ) ^ 2 * Real.log K) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ K hK) (Real.log_pos hr).le)
          (mul_le_mul_of_nonneg_left (h₂ K hK) ht)
    _ = _ := by ring

theorem sharp_multiplier (hsharp : gamma < a) (hr : 1 < r) :
    ∃ c : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖multiplier K z‖ ≤ (a-1/2)*(K:ℝ)^3*Real.log r+
        c*(K:ℝ)^2*Real.log K := by
  obtain ⟨c,h⟩ := sharp_clearing hsharp hr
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

theorem sharp_small (hsharp : gamma < a) (hz : 1 < ‖z‖) : Growth (fun K ↦ auxiliary K z (Z z)) ((a-1/2-1/9)*Real.log ‖z‖) := by
  obtain ⟨c,hc⟩ := sharp_multiplier hsharp hz
  let A := 2 * LambertAlgebraic.budget z ^ 4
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
  unfold exponent
  linarith [hc K hK z rfl,mul_le_mul_of_nonneg_right (QZeta3.bK_ge K) hr.le,
    mul_le_mul_of_nonneg_right (show (K:ℝ)/9 ≤ K^2 by nlinarith) hr.le]

end LambertHeight
