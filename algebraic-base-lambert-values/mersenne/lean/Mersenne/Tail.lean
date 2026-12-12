module

public import Mersenne.Series

@[expose] public section
noncomputable section
namespace Mersenne
open Polynomial QZeta3.Mix Finset
open LambertAlgebraic (norm_base inv_small no_root)
set_option linter.concreteInstances false
variable [Weights] {z : ℂ}

/-- Divided tail of the generating series, after removing the first i terms. -/
def tail (z : ℂ) (i a : ℕ) : ℂ := ∑' l : ℕ, mu z (i+l) * (z⁻¹^a)^l

theorem tail_summable (hz : 1 < ‖z‖) (i a : ℕ) :
    Summable fun l : ℕ ↦ mu z (i+l) * (z⁻¹^a)^l := by
  have h : Summable fun l ↦ ‖mu z (i+l)‖ := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr (norm_summable hz)
  apply Summable.of_norm_bounded h
  intro l
  rw [norm_mul,norm_pow,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (inv_small hz).le))

theorem tail_step (hz : 1 < ‖z‖) (i a : ℕ) :
    tail z i a = mu z i + z⁻¹^a * tail z (i+1) a := by
  rw [tail,(tail_summable hz i a).tsum_eq_zero_add,tail,← tsum_mul_left]
  simp only [add_zero,pow_zero,mul_one]
  congr 1
  exact tsum_congr fun l ↦ by rw [show i+(l+1)=i+1+l by omega,pow_succ];ring

def nodeTerm (z x : ℂ) (l : ℕ) :=
  quadratic z l * x^l - (if l = 0 then aeval z Weights.u else 0)

theorem diff_term (hz : 1 < ‖z‖) (a l : ℕ) :
    mu z l * (z⁻¹^a)^l - mu z l * (z⁻¹^(a+1))^l =
      nodeTerm z (z⁻¹^(a+1)) l := by
  by_cases h : l = 0
  · simp [h,mu,nodeTerm,quadratic]
  rw [nodeTerm,ite_eq_right h,sub_zero,← mul_sub,pow_succ (z⁻¹) a,mul_pow,← mul_one_sub,mu_eq hz l]
  have he : 1 - (z⁻¹)^l ≠ 0 := sub_ne_zero.mpr (by
    rw [inv_pow];exact (inv_ne_one.mpr (no_root hz (by omega))).symm)
  rw [mul_comm ((z⁻¹ ^ a)^l),← mul_assoc, div_mul_cancel₀ _ he]
  ring

theorem sum_node (z x : ℂ) (hx : ‖x‖ < 1) :
    ∑' l, nodeTerm z x l = aeval z Weights.u * (1-x)⁻¹ +
      aeval z Weights.v * (x/(1-x)^2) +
      aeval z Weights.w * (x*(1+x)/(1-x)^3) - aeval z Weights.u := by
  have h₁ := (hasSum_geometric_of_norm_lt_one hx).mul_left (aeval z Weights.u)
  have h₂ := (summable_pow_mul_geometric_of_norm_lt_one 1 hx).hasSum
  simp only [pow_one,tsum_coe_mul_geometric_of_norm_lt_one hx] at h₂
  have h₃ := (summable_pow_mul_geometric_of_norm_lt_one 2 hx).hasSum
  rw [tsum_sq_mul_geometric_of_norm_lt_one hx] at h₃
  have h₀ := hasSum_ite_eq (0:ℕ) (aeval z Weights.u)
  have hs := ((h₁.add (h₂.mul_left (aeval z Weights.v))).add
    (h₃.mul_left (aeval z Weights.w))).sub h₀
  refine Eq.trans ?_ hs.tsum_eq
  refine tsum_congr fun l ↦ ?_
  simp only [nodeTerm,quadratic]
  ring

theorem tail_zero (hz : 1 < ‖z‖) (a : ℕ) :
    tail z 0 a = Z z - S z a := by
  induction a with
  | zero => simp [tail,S,Z]
  | succ a ih =>
    have hv : ‖z⁻¹^(a+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (inv_small hz) (by omega)
    have hd : tail z 0 a - tail z 0 (a+1) =
        numerator z (z^(a+1))/(z^(a+1)-1)^3 := by
      rw [tail,tail,← (tail_summable hz 0 a).tsum_sub (tail_summable hz 0 (a+1))]
      simp only [zero_add,diff_term hz]
      rw [sum_node z _ hv]
      have hb := norm_base hz
      have hn := sub_ne_zero.mpr (no_root hz (show 0 < a+1 by omega))
      have he : 1-(z^(a+1))⁻¹ = (z^(a+1)-1)/z^(a+1) := by field_simp
      rw [inv_pow,he,numerator]
      field_simp
      <;> ring
    rw [ih] at hd
    rw [S,sum_Icc_succ_top (by omega : 1 ≤ a+1)]
    unfold S at hd
    linear_combination -hd

end Mersenne
