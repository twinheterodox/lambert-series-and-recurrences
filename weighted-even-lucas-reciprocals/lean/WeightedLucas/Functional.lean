module

public import WeightedLucas.Series
public import QCatalan.GenericSpecialization
public import LambertAlgebraic.Functional

@[expose] public section
noncomputable section
namespace WeightedLucas
open QCatalan.Generic Polynomial Finset
open LambertAlgebraic (sum_formula Bounded)
variable {z : ℂ}

theorem l_monomial (z : ℂ) (k : ℕ) :
    LpolyLinear z (X^k) = mu z k := by
  rw [LpolyLinear_apply,Specialization.Lpoly_eq_sum_range z _ (k+1) (by simp)]
  rw [sum_eq_single_of_mem k (by simp)]
  · simp
  · intro i _ hi
    rw [coeff_X_pow,ite_eq_right hi,zero_mul]

theorem l_shift (z : ℂ) (P : ℂ[X]) (l : ℕ) :
    LpolyLinear z (X^l * P) = ∑ i ∈ P.support, P.coeff i * mu z (i+l) := by
  simp_rw [sum_formula,l_monomial]

theorem all_bounded (hz : 1 < ‖z‖) (P : ℂ[X]) : ∃ c, Bounded (LpolyLinear z) P c := by
  let M := ∑' j, ‖mu z j‖
  refine ⟨∑ i ∈ P.support, ‖P.coeff i‖*M,fun l ↦ ?_⟩
  rw [l_shift]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_summable hz).le_tsum (i+l) (fun _ _ ↦ norm_nonneg _))
    (norm_nonneg _)

end WeightedLucas
