module

public import WeightedLucas.Functional
public import WeightedLucas.Tail
public import LambertAlgebraic.Euler

@[expose] public section
noncomputable section
namespace WeightedLucas
open QCatalan.Generic Polynomial Finset
variable {z : ℂ}

open LambertAlgebraic (euler euler_pow)

theorem euler_sum (x : ℂ) (P : ℂ[X]) :
    (euler P).eval x = ∑ i ∈ P.support, P.coeff i * ((i:ℂ) * x^i) := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,map_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,euler_pow]
  simp only [eval_smul,eval_pow,eval_X,smul_eq_mul]

theorem euler_zero {x : ℂ} {P : ℂ[X]} (h : (X-C x)^2 ∣ P) :
    (euler P).eval x = 0 := by
  obtain ⟨Q,rfl⟩ := h
  change (X * derivative ((X-C x)^2 * Q)).eval x = 0
  simp only [pow_succ,pow_zero,one_mul,derivative_mul,derivative_sub,derivative_X,derivative_C,
    eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_zero]
  ring

def scaled (z : ℂ) (m : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun j ↦ LinearMap.mulRight ℂ (mu z j * (z⁻¹^m)^j))

theorem scaled_step (hz : 1 < ‖z‖) (m : ℕ) (P : ℂ[X]) :
    scaled z m P + scaled z (m+2) P = (euler P).eval (z⁻¹^(m+1)) := by
  rw [euler_sum]
  change (∑ j ∈ P.support, P.coeff j * (mu z j * (z⁻¹^m)^j)) +
    (∑ j ∈ P.support, P.coeff j * (mu z j * (z⁻¹^(m+2))^j)) = _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [← mul_add,diff_term hz]

theorem remove_nodes (hz : 1 < ‖z‖) (m : ℕ) {P : ℂ[X]}
    (h : ∀ i ∈ Icc 1 m, (X-C (z⁻¹^(2*i-1)))^2 ∣ P) :
    ‖LpolyLinear z P‖ = ‖scaled z (2*m) P‖ := by
  induction m with
  | zero =>
    change ‖Lpoly z P‖ = ‖∑ i ∈ P.support, P.coeff i * (mu z i * (z⁻¹^0)^i)‖
    simp [Lpoly]
  | succ m ih =>
    rw [ih (fun i hi ↦ h i (mem_Icc.mpr (by have := mem_Icc.mp hi;omega)))]
    have ht := h (m+1) (by simp)
    rw [show 2*(m+1)-1=2*m+1 by omega] at ht
    have he := eq_neg_of_add_eq_zero_left ((scaled_step hz (2*m) P).trans (euler_zero ht))
    rw [he,norm_neg,show 2*(m+1)=2*m+2 by omega]

theorem scaled_pow (z : ℂ) (m i : ℕ) : scaled z m (X^i) = mu z i * (z⁻¹^m)^i := by
  change ∑ j ∈ (X^i : ℂ[X]).support, (X^i : ℂ[X]).coeff j * (mu z j * (z⁻¹^m)^j) = _
  simp [support_X_pow]

end WeightedLucas
