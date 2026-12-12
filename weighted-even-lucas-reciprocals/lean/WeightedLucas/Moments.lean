module

public import WeightedLucas.Euler
public import WeightedLucas.Nodes
public import LambertAlgebraic.Moments

@[expose] public section
noncomputable section
namespace WeightedLucas
open Polynomial Finset QCatalan.Generic Filter Topology
variable {z : ℂ} {P : ℂ[X]}

open LambertAlgebraic (norm_base inv_small affine_zero euler euler_pow sum_formula)

def moment (z : ℂ) (P : ℂ[X]) (m l : ℕ) :=
  ∑ i ∈ P.support, P.coeff i * mu z (i+l) * (z⁻¹^m)^i

theorem moment_scaled (z : ℂ) (P : ℂ[X]) (m l : ℕ) :
    scaled z m (X^l * P) = moment z P m l * (z⁻¹^m)^l := by
  rw [sum_formula,moment,sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [scaled_pow,pow_add];ring

theorem moment_limit (hz : 1 < ‖z‖) (P : ℂ[X]) (m : ℕ) :
    Tendsto (moment z P m) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (fun l : ℕ ↦ P.coeff i * mu z (i+l) * (z⁻¹^m)^i)
      atTop (𝓝 0) := by
    simpa [Function.comp_def,add_comm] using ((((mu_summable hz).tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat i)).const_mul (P.coeff i)).mul_const ((z⁻¹^m)^i))
  unfold moment;simpa only [sum_const_zero] using tendsto_finsetSum P.support (fun i _ ↦ h i)

theorem moment_step (hz : 1 < ‖z‖) (m : ℕ) (h : ∀ l, moment z P m l = 0) (l : ℕ) :
    moment z P (m+2) l * (z⁻¹)^l =
      P.eval (z⁻¹^(m+1)) * l + (euler P).eval (z⁻¹^(m+1)) := by
  have e := scaled_step hz m (X^l * P)
  rw [moment_scaled,h,zero_mul,moment_scaled,zero_add,
    show m+2=m+1+1 by omega,pow_succ z⁻¹ (m+1),mul_pow,mul_comm ((z⁻¹^(m+1))^l),
    ← mul_assoc] at e
  change moment z P (m+1+1) l * _ * _ = _ at e
  apply mul_right_cancel₀ (pow_ne_zero l (pow_ne_zero (m+1) (inv_ne_zero (norm_base hz))))
  rw [e]
  change (_ * derivative _).eval _ = _
  rw [derivative_mul,mul_add,eval_add,eval_mul,eval_mul,eval_mul,eval_mul,eval_X,eval_pow,eval_X]
  have hx := euler_pow l
  change X * derivative (X^l : ℂ[X]) = _ at hx
  simp only [euler,LinearMap.comp_apply,LinearMap.mulLeft_apply,eval_mul,eval_X]
  have h' := congrArg (fun Q : ℂ[X] ↦ Q.eval (z⁻¹^(m+1))) hx
  simp only [eval_mul,eval_X,eval_smul,smul_eq_mul,eval_pow] at h'
  linear_combination P.eval (z⁻¹^(m+1)) * h'

theorem moment_propagate (hz : 1 < ‖z‖) (m : ℕ) (h : ∀ l, moment z P m l = 0) :
    P.eval (z⁻¹^(m+1)) = 0 ∧ ∀ l, moment z P (m+2) l = 0 := by
  have ht := ((moment_limit hz P (m+2)).mul
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (inv_small hz))).congr (moment_step hz m h)
  rw [zero_mul] at ht
  obtain ⟨ha,hb⟩ := affine_zero ht
  refine ⟨ha,fun l ↦ ?_⟩
  have he := moment_step hz m h l
  rw [ha,hb,zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (inv_ne_zero (norm_base hz)))

theorem shift_exists (hz : 1 < ‖z‖) (hp : P ≠ 0) :
    ∃ l : ℕ, LpolyLinear z (X^l*P) ≠ 0 := by
  by_contra! h
  have he (m : ℕ) : ∀ l, moment z P (2*m) l = 0 := by
    induction m with
    | zero => intro l;simpa only [moment,l_shift,mul_zero,pow_zero,one_pow,mul_one] using h l
    | succ m ih => rw [Nat.mul_succ]; exact (moment_propagate hz (2*m) ih).2
  have hi : Function.Injective (fun m : ℕ ↦ z⁻¹^(2*m+1)) := by
    intro a b e
    simp only [inv_pow,inv_inj] at e
    have ht := LambertAlgebraic.distinct_nodes hz e
    omega
  obtain ⟨m,hm⟩ := (hi.tendsto_cofinite.eventually (eventually_eval_ne_zero_cofinite hp)).exists
  exact hm (moment_propagate hz (2*m) (he m)).1

end WeightedLucas
