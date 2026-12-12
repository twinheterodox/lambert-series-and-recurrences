module

public import LambertAlgebraic.Euler
public import LambertAlgebraic.Nodes

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial Finset QZeta3.Generic Filter Topology
variable {z : ℂ} {P : ℂ[X]}

theorem affine_zero {a b : ℂ}
    (h : Tendsto (fun l : ℕ ↦ a*l+b) atTop (𝓝 0)) : a = 0 ∧ b = 0 := by
  have ha : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 0) := by
    rw [← sub_zero (0:ℂ)]
    exact ((h.comp (tendsto_add_atTop_nat 1)).sub h).congr (fun l ↦ by simp [Function.comp_def];ring)
  have ea : a = 0 := tendsto_nhds_unique tendsto_const_nhds ha
  simp only [ea,zero_mul,zero_add] at h
  exact ⟨ea,tendsto_nhds_unique tendsto_const_nhds h⟩

theorem quadratic_zero {a b c : ℂ}
    (h : Tendsto (fun l : ℕ ↦ a*(l:ℂ)^2+b*l+c) atTop (𝓝 0)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha : Tendsto (fun l : ℕ ↦ 2*a*l+(a+b)) atTop (𝓝 0) := by
    rw [← sub_zero (0:ℂ)]
    exact ((h.comp (tendsto_add_atTop_nat 1)).sub h).congr
      (fun l ↦ by simp [Function.comp_def];ring)
  have ea : a = 0 := (mul_eq_zero.mp (affine_zero ha).1).resolve_left (by norm_num)
  simp only [ea,zero_mul,zero_add] at h
  exact ⟨ea,affine_zero h⟩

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

def squareSum (x : ℂ) (P : ℂ[X]) (l : ℕ) :=
  ∑ i ∈ P.support, P.coeff i * ((i+l:ℂ)^2 * x^i)

theorem squareSum_expand (x : ℂ) (P : ℂ[X]) (l : ℕ) :
    squareSum x P l = P.eval x * (l:ℂ)^2 + (2 * (euler P).eval x)*l +
      (euler (euler P)).eval x := by
  rw [squareSum,euler_sum]
  conv_rhs =>
    lhs;lhs;lhs;rw [P.as_sum_support_C_mul_X_pow,eval_finsetSum]
  conv_rhs =>
    lhs;rhs;lhs;rhs;rw [P.as_sum_support_C_mul_X_pow,map_sum,eval_finsetSum]
  rw [mul_sum,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,euler_pow]
  simp only [eval_smul,smul_eq_mul,eval_pow,eval_X]
  ring

theorem moment_step (hz : 1 < ‖z‖) (m : ℕ) (h : ∀ l, moment z P m l = 0) (l : ℕ) :
    -moment z P (m+1) l = squareSum (z⁻¹^(m+1)) P l := by
  have e := scaled_step hz m (X^l * P)
  rw [moment_scaled,h,zero_mul,moment_scaled,zero_sub,← neg_mul] at e
  apply mul_right_cancel₀ (pow_ne_zero l (pow_ne_zero (m+1) (inv_ne_zero (norm_base hz))))
  rw [e,squareSum,sum_mul]
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,mul_sum,map_sum,map_sum,eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm,← pow_add,← Polynomial.smul_eq_C_mul,map_smul,euler_pow,
    map_smul,map_smul,euler_pow]
  simp only [eval_smul,smul_eq_mul,eval_pow,eval_X,Nat.cast_add,eval_mul,pow_add]
  ring

theorem moment_propagate (hz : 1 < ‖z‖) (m : ℕ) (h : ∀ l, moment z P m l = 0) :
    P.eval (z⁻¹^(m+1)) = 0 ∧ ∀ l, moment z P (m+1) l = 0 := by
  have ht : Tendsto (fun l ↦ squareSum (z⁻¹^(m+1)) P l) atTop (𝓝 (-0)) := (moment_limit hz P (m+1)).neg.congr (moment_step hz m h)
  simp only [neg_zero,squareSum_expand] at ht
  obtain ⟨ha,hb,hc⟩ := quadratic_zero ht
  refine ⟨ha,fun l ↦ neg_eq_zero.mp ?_⟩
  rw [moment_step hz m h,squareSum_expand,ha,hb,hc];ring

theorem shift_exists (hz : 1 < ‖z‖) (hp : P ≠ 0) :
    ∃ l : ℕ, LpolyLinear z (X^l*P) ≠ 0 := by
  by_contra! h
  have he (m : ℕ) : ∀ l, moment z P m l = 0 := by
    induction m with
    | zero => intro l;simpa only [moment,l_shift,pow_zero,one_pow,mul_one] using h l
    | succ m ih => exact (moment_propagate hz m ih).2
  have hi : Function.Injective (fun m : ℕ ↦ z⁻¹^(m+1)) := by
    intro a b e
    simp only [inv_pow,inv_inj] at e
    exact Nat.succ.inj (distinct_nodes hz e)
  obtain ⟨m,hm⟩ := (hi.tendsto_cofinite.eventually (eventually_eval_ne_zero_cofinite hp)).exists
  exact hm (moment_propagate hz m (he m)).1

end LambertAlgebraic
