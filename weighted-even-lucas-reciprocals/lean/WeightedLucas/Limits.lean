module

public import WeightedLucas.Singular
public import LambertAlgebraic.Limits

@[expose] public section
noncomputable section
namespace WeightedLucas
open LambertAlgebraic (norm_base inv_small sum_formula)
open Polynomial Finset QCatalan.Generic Filter Topology
variable {z : ℂ} {P : ℂ[X]}

theorem eval_ratio (hz : 1 < ‖z‖) {d : ℕ} (hd : P.natDegree ≤ d) :
    Tendsto (fun a : ℕ ↦ P.eval (z^(2*a)) / (z^(2*a))^d) atTop (𝓝 (P.coeff d)) := by
  exact (LambertAlgebraic.eval_ratio hz hd).comp
    (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id)

theorem err_limit_pow (hz : 1 < ‖z‖) (i : ℕ) :
    Tendsto (fun a : ℕ ↦ err z a (X^i)) atTop (𝓝 0) := by
  have h : Summable fun l ↦ ‖mu z (i+l)‖ := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr (norm_summable hz)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (inv_small hz)).const_mul
    (∑' l : ℕ, ‖mu z (i+l)‖)
  rw [mul_zero] at ht
  refine squeeze_zero_norm (fun a ↦ ?_) (ht.comp
    (tendsto_atTop_mono (fun n : ℕ ↦ show n ≤ 2*n by omega) tendsto_id))
  simp only [Function.comp_apply]
  rw [err_pow,div_eq_mul_inv,norm_mul,← inv_pow,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hle (l : ℕ) : ‖mu z (i+l) * (z⁻¹^(2*a))^l‖ ≤ ‖mu z (i+l)‖ := by
    rw [norm_mul,norm_pow,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (inv_small hz).le))
  have ht' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle h
  exact (norm_tsum_le_tsum_norm ht').trans (ht'.tsum_le_tsum hle h)

theorem err_limit (hz : 1 < ‖z‖) (P : ℂ[X]) :
    Tendsto (fun a : ℕ ↦ err z a P) atTop (𝓝 0) := by
  have h := tendsto_finsetSum P.support (fun i _ ↦ (err_limit_pow hz i).const_mul (P.coeff i))
  simp only [mul_zero,sum_const_zero] at h
  apply h.congr
  intro a
  simpa only [pow_zero,one_mul,add_zero] using (sum_formula (err z a) P 0).symm

theorem err_mul_X (hz : 1 < ‖z‖) (a l : ℕ) (P : ℂ[X]) :
    err z a (X^(l+1)*P) = z^(2*a) * err z a (X^l*P) - LpolyLinear z (X^l*P) := by
  rw [sum_formula,sum_formula,l_shift,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_assoc,err_step hz];ring

theorem leading_err (hz : 1 < ‖z‖) (h : ℕ)
    (hp : ∀ l < h, LpolyLinear z (X^l*P) = 0) :
    Tendsto (fun a : ℕ ↦ (z^(2*a))^(h+1)*err z a P) atTop (𝓝 (LpolyLinear z (X^h*P))) := by
  have he (a l : ℕ) (hl : l ≤ h) : err z a (X^l*P) = (z^(2*a))^l * err z a P := by
    induction l with
    | zero => simp
    | succ l ih => rw [err_mul_X hz,hp l hl,sub_zero,ih (by omega),pow_succ',mul_assoc]
  have ht := (err_limit hz (X^(h+1)*P)).add_const (LpolyLinear z (X^h*P))
  rw [zero_add] at ht
  exact ht.congr (fun a ↦ by rw [err_mul_X hz,sub_add_cancel,he a h le_rfl,pow_succ',mul_assoc])

end WeightedLucas
