module

public import LambertAlgebraic.Functional

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open QZeta3.Generic Polynomial Finset
variable {z : ℂ}

def euler : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  (LinearMap.mulLeft ℂ X).comp derivative

theorem euler_pow (i : ℕ) : euler (X^i) = (i:ℂ) • X^i := by
  change X * derivative (X^i : ℂ[X]) = _
  cases i with
  | zero => simp
  | succ i => rw [derivative_X_pow,Nat.add_sub_cancel,Polynomial.smul_eq_C_mul,
      mul_left_comm,← pow_succ']

theorem euler_sum (x : ℂ) (P : ℂ[X]) :
    (euler (euler P)).eval x = ∑ i ∈ P.support, P.coeff i * ((i:ℂ)^2 * x^i) := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,map_sum,map_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,euler_pow,map_smul,map_smul,euler_pow]
  simp only [eval_smul,eval_pow,eval_X,smul_eq_mul]
  ring

theorem euler_zero {x : ℂ} {P : ℂ[X]} (h : (X-C x)^3 ∣ P) :
    (euler (euler P)).eval x = 0 := by
  obtain ⟨Q,rfl⟩ := h
  change (X * derivative (X * derivative ((X-C x)^3 * Q))).eval x = 0
  simp only [pow_succ,pow_zero,one_mul,derivative_mul,derivative_add,derivative_sub,derivative_X,derivative_C,
    eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one,eval_zero]
  ring

def scaled (z : ℂ) (m : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun j ↦ LinearMap.mulRight ℂ (mu z j * (z⁻¹^m)^j))

theorem scaled_step (hz : 1 < ‖z‖) (m : ℕ) (P : ℂ[X]) :
    scaled z m P - scaled z (m+1) P = (euler (euler P)).eval (z⁻¹^(m+1)) := by
  rw [euler_sum]
  change (∑ j ∈ P.support, P.coeff j * (mu z j * (z⁻¹^m)^j)) -
    (∑ j ∈ P.support, P.coeff j * (mu z j * (z⁻¹^(m+1))^j)) = _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [← mul_sub,diff_term hz]

theorem remove_nodes (hz : 1 < ‖z‖) (m : ℕ) {P : ℂ[X]}
    (h : ∀ i ∈ Icc 1 m, (X-C (z⁻¹^i))^3 ∣ P) :
    LpolyLinear z P = scaled z m P := by
  induction m with
  | zero =>
    change Lpoly z P = ∑ i ∈ P.support, P.coeff i * (mu z i * (z⁻¹^0)^i)
    simp [Lpoly]
  | succ m ih =>
    rw [ih (fun i hi ↦ h i (mem_Icc.mpr (by have := mem_Icc.mp hi;omega)))]
    exact sub_eq_zero.mp ((scaled_step hz m P).trans (euler_zero (h _ (by simp))))

theorem scaled_pow (z : ℂ) (m i : ℕ) : scaled z m (X^i) = mu z i * (z⁻¹^m)^i := by
  change ∑ j ∈ (X^i : ℂ[X]).support, (X^i : ℂ[X]).coeff j * (mu z j * (z⁻¹^m)^j) = _
  simp [support_X_pow]

end LambertAlgebraic
