module

public import Mersenne.Euler
public import Mersenne.Nodes
public import LambertAlgebraic.Moments

@[expose] public section
noncomputable section
namespace Mersenne
open Polynomial Finset QZeta3.Mix Filter Topology
open LambertAlgebraic (quadratic_zero norm_base euler sum_formula)
set_option linter.concreteInstances false
variable [Weights] {z : ℂ} {P : ℂ[X]}

def Active (z : ℂ) : Prop :=
  aeval z Weights.u ≠ 0 ∨ aeval z Weights.v ≠ 0 ∨ aeval z Weights.w ≠ 0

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

def qsum (z x : ℂ) (P : ℂ[X]) (l : ℕ) :=
  ∑ i ∈ P.support, P.coeff i * (quadratic z ((i:ℂ)+↑(l+1:ℕ)) * x^i)

local notation "U" => aeval z Weights.u
local notation "V" => aeval z Weights.v
local notation "W₀" => aeval z Weights.w

theorem expand (x : ℂ) (P : ℂ[X]) (l : ℕ) :
    qsum z x P l = W₀ * P.eval x * (l:ℂ)^2 +
       ((V + 2*W₀) * P.eval x + (2*W₀)*(euler P).eval x) * l +
       ((U+V+W₀)*P.eval x + (V+2*W₀)*(euler P).eval x + W₀*(euler (euler P)).eval x) := by
  rw [qsum,LambertAlgebraic.euler_sum x P,first_sum x P,zeroth_sum x P]
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [quadratic,Nat.cast_add,Nat.cast_one]
  ring

theorem moment_step (hz : 1 < ‖z‖) (m : ℕ) (h : ∀ l, moment z P m (l+1) = 0) (l : ℕ) :
    -moment z P (m+1) (l+1) = qsum z (z⁻¹^(m+1)) P l := by
  apply mul_right_cancel₀ (pow_ne_zero (l+1) (pow_ne_zero (m+1) (inv_ne_zero (norm_base hz))))
  rw [neg_mul,← zero_sub,← show moment z P m (l+1) * (z⁻¹^m)^(l+1) = 0 by rw [h,zero_mul]]
  rw [moment,moment,qsum,sum_mul,sum_mul,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc,mul_assoc,mul_assoc,mul_assoc,← pow_add,← pow_add,← mul_sub,diff_term hz,
    nodeTerm,ite_eq_right (by omega),sub_zero,pow_add,Nat.cast_add]
  ring

theorem moment_propagate (hz : 1 < ‖z‖) (ha : Active z) (m : ℕ)
    (h : ∀ l, moment z P m (l+1) = 0) :
    P.eval (z⁻¹^(m+1)) = 0 ∧ ∀ l, moment z P (m+1) (l+1) = 0 := by
  have ht : Tendsto (fun l ↦ qsum z (z⁻¹^(m+1)) P l) atTop (𝓝 (-0)) :=
    ((moment_limit hz P (m+1)).comp (tendsto_add_atTop_nat 1)).neg.congr (moment_step hz m h)
  simp only [neg_zero,expand] at ht
  obtain ⟨hw,hv,hu⟩ := quadratic_zero ht
  constructor
  · by_contra hp
    have ew := (mul_eq_zero.mp hw).resolve_right hp
    simp only [ew,mul_zero,zero_mul,add_zero] at hv hu
    have ev := (mul_eq_zero.mp hv).resolve_right hp
    simp only [ev,zero_mul,add_zero] at hu
    have eu := (mul_eq_zero.mp hu).resolve_right hp
    exact ha.elim (· eu) (fun hv' ↦ hv'.elim (· ev) (· ew))
  · intro l
    apply neg_eq_zero.mp
    rw [moment_step hz m h,expand,hw,hv,hu];ring

theorem shift_exists (hz : 1 < ‖z‖) (ha : Active z) (hp : P ≠ 0) :
    ∃ l : ℕ, LpolyLinear z (X^l*P) ≠ 0 := by
  by_contra! h
  have he (m : ℕ) : ∀ l, moment z P m (l+1) = 0 := by
    induction m with
    | zero => intro l;simpa only [moment,l_shift,pow_zero,one_pow,mul_one] using h (l+1)
    | succ m ih => exact (moment_propagate hz ha m ih).2
  have hi : Function.Injective (fun m : ℕ ↦ z⁻¹^(m+1)) := by
    intro a b e
    simp only [inv_pow,inv_inj] at e
    exact Nat.succ.inj (distinct_nodes hz e)
  obtain ⟨m,hm⟩ := (hi.tendsto_cofinite.eventually (eventually_eval_ne_zero_cofinite hp)).exists
  exact hm (moment_propagate hz ha m (he m)).1

end Mersenne
