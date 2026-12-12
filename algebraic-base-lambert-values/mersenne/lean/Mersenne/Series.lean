module

public import Mixed.GenericGram
public import Mixed.GenericSpecialization
public import LambertAlgebraic.Functional

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3.Mix Polynomial Finset
open LambertAlgebraic (norm_base inv_small no_root)
set_option linter.concreteInstances false
variable [Weights] {z : ℂ}

def Z (z : ℂ) := ∑' j, mu z j

def amplitude (z : ℂ) := ‖aeval z Weights.u‖ + ‖aeval z Weights.v‖ + ‖aeval z Weights.w‖

theorem amp_nonneg (z : ℂ) : 0 ≤ amplitude z := by unfold amplitude;positivity

theorem mu_eq (hz : 1 < ‖z‖) (j : ℕ) :
    mu z j = quadratic z j * (z⁻¹)^j / (1 - (z⁻¹)^j) := by
  by_cases hj : j = 0
  · simp [mu,hj]
  rw [mu,ite_eq_right hj,inv_pow]
  have h := norm_base hz
  have he : 1 - (z ^ j)⁻¹ = (z^j-1)/z^j := by field_simp
  rw [he,div_div_eq_mul_div,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h),mul_one]

theorem norm_mu_le (hz : 1 < ‖z‖) (j : ℕ) :
    ‖mu z j‖ ≤ amplitude z * ‖QZeta3.Generic.mu z j‖ := by
  by_cases hj : j = 0
  · simp [hj,mu,QZeta3.Generic.mu]
  rw [mu,QZeta3.Generic.mu,ite_eq_right hj,ite_eq_right hj,norm_div,norm_div,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_pow,Complex.norm_natCast]
  have h : (1:ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
  have h' : (j:ℝ) ≤ (j:ℝ)^2 := by nlinarith
  unfold quadratic amplitude
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,add_mul,add_mul]
  exact add_le_add (add_le_add
    (le_mul_of_one_le_right (norm_nonneg _) (h.trans h'))
    (mul_le_mul_of_nonneg_left h' (norm_nonneg _))) le_rfl

theorem norm_summable (hz : 1 < ‖z‖) : Summable fun l ↦ ‖mu z l‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_mu_le hz)
    ((LambertAlgebraic.norm_summable hz).mul_left _)

theorem mu_summable (hz : 1 < ‖z‖) : Summable (mu z) :=
  Summable.of_norm_bounded (norm_summable hz) (fun _ ↦ le_rfl)

end Mersenne
