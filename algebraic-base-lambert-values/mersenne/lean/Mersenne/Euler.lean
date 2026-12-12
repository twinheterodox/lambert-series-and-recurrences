module

public import Mersenne.Functional
public import LambertAlgebraic.Euler

@[expose] public section
noncomputable section
namespace Mersenne
open Polynomial Finset QZeta3.Mix
open LambertAlgebraic (euler euler_pow euler_sum euler_zero)
set_option linter.concreteInstances false
variable [Weights] {z : ℂ}

theorem first_sum (x : ℂ) (P : ℂ[X]) :
    (euler P).eval x = ∑ i ∈ P.support, P.coeff i * ((i:ℂ) * x^i) := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,map_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,euler_pow]
  simp only [eval_smul,eval_pow,eval_X,smul_eq_mul]

theorem zeroth_sum (x : ℂ) (P : ℂ[X]) :
    P.eval x = ∑ i ∈ P.support, P.coeff i * x^i := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,eval_finsetSum]
  simp only [eval_mul,eval_C,eval_pow,eval_X]

def scaled (z : ℂ) (m : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun j ↦ LinearMap.mulRight ℂ (mu z j * (z⁻¹^m)^j))

theorem scaled_step (hz : 1 < ‖z‖) (m : ℕ) (P : ℂ[X]) (hp : P.eval 0 = 0) :
    scaled z m P - scaled z (m+1) P =
      aeval z Weights.u * P.eval (z⁻¹^(m+1)) +
      aeval z Weights.v * (euler P).eval (z⁻¹^(m+1)) +
      aeval z Weights.w * (euler (euler P)).eval (z⁻¹^(m+1)) := by
  rw [euler_sum,first_sum,zeroth_sum]
  change (∑ j ∈ P.support, P.coeff j * (mu z j * (z⁻¹^m)^j)) -
    (∑ j ∈ P.support, P.coeff j * (mu z j * (z⁻¹^(m+1))^j)) = _
  rw [← sum_sub_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hn : j ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp hj ((coeff_zero_eq_eval_zero P).trans hp)
  rw [← mul_sub,diff_term hz,nodeTerm,ite_eq_right hn,quadratic]
  ring

theorem remove_nodes (hz : 1 < ‖z‖) (m : ℕ) {P : ℂ[X]}
    (hp : 0 < m → P.eval 0 = 0)
    (h : ∀ i ∈ Icc 1 m, (X-C (z⁻¹^i))^3 ∣ P) :
    LpolyLinear z P = scaled z m P := by
  induction m with
  | zero =>
    change Lpoly z P = ∑ i ∈ P.support, P.coeff i * (mu z i * (z⁻¹^0)^i)
    simp [Lpoly]
  | succ m ih =>
    rw [ih (fun _ ↦ hp (by omega)) (fun i hi ↦ h i (mem_Icc.mpr (by have := mem_Icc.mp hi;omega)))]
    apply sub_eq_zero.mp
    have hd := h (m+1) (by simp)
    rw [scaled_step hz m P (hp (by omega)),euler_zero hd]
    obtain ⟨Q,rfl⟩ := hd
    change _ + _ * (X * derivative _).eval _ + _ = _
    simp [derivative_mul,derivative_pow]

theorem scaled_pow (z : ℂ) (m i : ℕ) : scaled z m (X^i) = mu z i * (z⁻¹^m)^i := by
  change ∑ j ∈ (X^i : ℂ[X]).support, (X^i : ℂ[X]).coeff j * (mu z j * (z⁻¹^m)^j) = _
  simp [support_X_pow]

end Mersenne
