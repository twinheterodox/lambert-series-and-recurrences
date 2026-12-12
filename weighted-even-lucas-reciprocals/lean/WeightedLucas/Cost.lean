module

public import WeightedLucas.Integral
public import LambertAlgebraic.Cyclo
public import QCatalan.Combinatorics

@[expose] public section
noncomputable section
namespace WeightedLucas
open LambertAlgebraic (phi phi_ne phi_bound norm_base)
open Polynomial Finset QCatalan QCatalan.Generic
variable {z : ℂ} {r : ℝ}

theorem clearing_ne (hz : 1 < ‖z‖) (K : ℕ) :
    aeval z (cyclotomicClearing K) ≠ 0 := by
  simp only [cyclotomicClearing,map_prod,map_pow]
  exact prod_ne_zero_iff.mpr fun d hd ↦ pow_ne_zero _ (phi_ne hz d (mem_Icc.mp hd).1)

theorem mult_ne (hz : 1 < ‖z‖) (K : ℕ) : multiplier K z ≠ 0 :=
  div_ne_zero (clearing_ne hz K) (pow_ne_zero _ (norm_base hz))

theorem log_clearing (hz : 1 < ‖z‖) (K : ℕ) :
    Real.log ‖aeval z (cyclotomicClearing K)‖ =
      ∑ d ∈ Icc 1 (4*K), (rawE K d:ℝ)*Real.log ‖phi z d‖ := by
  simp only [cyclotomicClearing,map_prod,map_pow,norm_prod,norm_pow]
  change Real.log (∏ x ∈ Icc 1 (4*K), ‖phi z x‖ ^ rawE K x) = _
  rw [Real.log_prod (s := Icc 1 (4*K)) (f := fun d ↦ ‖phi z d‖ ^ rawE K d) (fun d hd ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr
    (phi_ne hz d (mem_Icc.mp hd).1)))]
  exact sum_congr rfl fun _ _ ↦ Real.log_pow ..

theorem clearing_bound (hr : 1 < r) :
    ∃ c : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖aeval z (cyclotomicClearing K)‖ ≤
        115552/99225*(K : ℝ)^3*Real.log r+c*(K : ℝ)^2*(1+Real.log K) := by
  let c₁ : ℝ := 9000000000
  let c₂ : ℝ := 20
  let t := ((1-r⁻¹)⁻¹)^2
  have ht : 0 ≤ t := sq_nonneg _
  refine ⟨c₁ * Real.log r + t * c₂, fun K hK z he ↦ ?_⟩
  have hz : 1 < ‖z‖ := he.symm ▸ hr
  rw [log_clearing hz K]
  calc ∑ d ∈ Icc 1 (4*K), (rawE K d : ℝ) * Real.log ‖phi z d‖
      ≤ ∑ d ∈ Icc 1 (4*K), (rawE K d : ℝ) * ((Nat.totient d : ℝ) * Real.log r + t) := by
        refine sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [norm_inv,he,t] using phi_bound hz d (mem_Icc.mp hd).1
    _ = Real.log r * (∑ d ∈ Icc 1 (4*K), (rawE K d : ℝ) * (Nat.totient d : ℝ)) +
          t * (∑ d ∈ Icc 1 (4*K), (rawE K d : ℝ)) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun d _ ↦ by ring
    _ ≤ Real.log r * (115552/99225*(K : ℝ)^3+c₁*(K : ℝ)^2*(1+Real.log K)) +
          t * (c₂ * (K : ℝ) ^ 2 * (1+Real.log K)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by simpa [rawCost,c₁] using sum_rawE_totient_le K (by omega)) (Real.log_pos hr).le)
          (mul_le_mul_of_nonneg_left (sum_rawE_le K) ht)
    _ = _ := by ring

theorem cost_bound (hr : 1 < r) :
    ∃ c d : ℝ, ∀ K : ℕ, 2 ≤ K → ∀ z : ℂ, ‖z‖ = r →
      Real.log ‖multiplier K z‖ ≤ (115552/99225-5/6)*(K:ℝ)^3*Real.log r+
        c*(K:ℝ)^2*Real.log K+d*(K:ℝ)^2 := by
  obtain ⟨c,h⟩ := clearing_bound hr
  refine ⟨c,c+Real.log r, fun K hK z he ↦ ?_⟩
  have hz : 1 < ‖z‖ := he.symm ▸ hr
  rw [multiplier,norm_div,Real.log_div (norm_ne_zero_iff.mpr (clearing_ne hz _))
    (norm_ne_zero_iff.mpr (pow_ne_zero _ (norm_base hz))),norm_pow,he,Real.log_pow]
  have hl := Real.log_pos hr
  have h2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  linarith [h K hK z he,mul_le_mul_of_nonneg_right (cK_cubic_bounds K).1 hl.le,
    mul_le_mul_of_nonneg_right (show (K:ℝ)+1 ≤ K^2 by nlinarith) hl.le]

end WeightedLucas
