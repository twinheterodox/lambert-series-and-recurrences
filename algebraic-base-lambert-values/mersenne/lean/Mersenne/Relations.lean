module

public import Mersenne.Bridge

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open Polynomial QZeta3.Mix Finset

variable {z : ℂ} {a : ℕ}

def err (z : ℂ) (a : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun j ↦ LinearMap.mulRight ℂ (tail z j a / z^a))

theorem err_pow (z : ℂ) (a i : ℕ) :
    err z a (X^i) = tail z i a / z^a := by
  change ∑ j ∈ (X^i : ℂ[X]).support, (X^i : ℂ[X]).coeff j * (tail z j a / z^a) = _
  simp [support_X_pow]

theorem err_step (hz : 1 < ‖z‖) (a i : ℕ) :
    err z a (X^(i+1)) = z^a * err z a (X^i) - mu z i := by
  simp only [err_pow]
  rw [tail_step hz i,inv_pow,mul_div_cancel₀ _ (pow_ne_zero _ (norm_base hz))]
  ring

theorem err_omit (hz : 1 < ‖z‖) {K : ℕ} (ha : a ∈ Icc 1 K) (P : ℂ[X]) :
    err z a P = W hz K (omitFactor z K a * P) / z^a := by
  suffices h : err z a P * z^a = W hz K (omitFactor z K a * P) from
    (eq_div_iff (pow_ne_zero _ (norm_base hz))).mpr h
  conv_lhs => rw [← one_mul P,← pow_zero (X:ℂ[X]),sum_formula]
  simp only [add_zero,err_pow,sum_mul,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (norm_base hz))]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow,mul_sum,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm _ (C _),← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,W_omit hz ha]
  congr 1
  exact tsum_congr fun l ↦ by rw [← pow_add,l_monomial,add_comm,mul_comm]

def cross (z : ℂ) (P Q : ℂ[X]) (a : ℕ) :=
  P.eval (z^a) * err z a Q - Q.eval (z^a) * err z a P

/-- Interpolation uses the cancellation of the polynomial parts at infinity. -/
theorem cross_monomials (hz : 1 < ‖z‖) (k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    ∃ A : ℂ[X], A.degree < (k : WithBot ℕ) ∧
      ∀ a : ℕ, A.eval (z^a) = cross z (X^i) (X^j) a := by
  induction k generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    exact ⟨0,by simp,fun a ↦ by simp [hi,hj,cross]⟩
  | succ k ih =>
    have grow {A : ℂ[X]} (hd : A.degree < (k : WithBot ℕ)) :
        (X*A).degree < ((k+1:ℕ):WithBot ℕ) := by
      rw [mul_comm,degree_mul_X,Nat.cast_succ]
      exact WithBot.add_lt_add_right (by simp) hd
    have small {i : ℕ} (h : i ≤ k) (c : ℂ) :
        (C c * X^i).degree < ((k+1:ℕ):WithBot ℕ) :=
      (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)
    rcases lt_trichotomy i j with h|rfl|h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      obtain ⟨A,hd,he⟩ := ih i j (by omega) (by omega)
      refine ⟨X*A-C (mu z j)*X^i,(degree_sub_le _ _).trans_lt (max_lt (grow hd) (small (i := i) (by omega) _)),fun a ↦ ?_⟩
      rw [eval_sub,eval_mul,eval_X,he,cross,cross,err_step hz]
      simp only [eval_pow,eval_X,eval_mul,eval_C,pow_succ]
      ring
    · exact ⟨0,by simp,fun a ↦ by simp [cross]⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      obtain ⟨A,hd,he⟩ := ih i j (by omega) (by omega)
      refine ⟨X*A+C (mu z i)*X^j,(degree_add_le _ _).trans_lt (max_lt (grow hd) (small (i := j) (by omega) _)),fun a ↦ ?_⟩
      rw [eval_add,eval_mul,eval_X,he,cross,cross,err_step hz]
      simp only [eval_pow,eval_X,eval_mul,eval_C,pow_succ]
      ring

end Mersenne
