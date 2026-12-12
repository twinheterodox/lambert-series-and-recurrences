module

public import Mersenne.Singular

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open Polynomial Finset QZeta3.Mix Filter Topology
variable {z : ℂ} {P : ℂ[X]}

theorem eval_ratio (hz : 1 < ‖z‖) {d : ℕ} (hd : P.natDegree ≤ d) :
    Tendsto (fun a : ℕ ↦ P.eval (z^a) / (z^a)^d) atTop (𝓝 (P.coeff d)) := by
  have ht (i : ℕ) (hi : i ∈ range d) :
      Tendsto (fun a : ℕ ↦ P.coeff i * (z^a)^i / (z^a)^d) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖z⁻¹^(d-i)‖ < 1 by
      rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (inv_small hz) (by have := mem_range.mp hi;omega))
    have hn := norm_base hz
    rw [← mul_zero (P.coeff i)]
    apply (h.const_mul (P.coeff i)).congr
    intro a
    rw [pow_right_comm,inv_pow,inv_pow,← div_eq_mul_inv]
    apply (div_eq_div_iff (pow_ne_zero (d-i) (pow_ne_zero a hn)) (pow_ne_zero d (pow_ne_zero a hn))).mpr
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le (mem_range.mp hi).le]
  have ht' := (tendsto_finsetSum (range d) ht).add_const (P.coeff d)
  simp only [sum_const_zero,zero_add] at ht'
  apply ht'.congr
  intro a
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),sum_range_succ,add_div,sum_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (norm_base hz)))]

theorem err_limit_pow (hz : 1 < ‖z‖) (i : ℕ) :
    Tendsto (fun a : ℕ ↦ err z a (X^i)) atTop (𝓝 0) := by
  have h : Summable fun l ↦ ‖mu z (i+l)‖ := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr (norm_summable hz)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (inv_small hz)).const_mul
    (∑' l : ℕ, ‖mu z (i+l)‖)
  rw [mul_zero] at ht
  refine squeeze_zero_norm (fun a ↦ ?_) ht
  rw [err_pow,div_eq_mul_inv,norm_mul,← inv_pow,norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hle (l : ℕ) : ‖mu z (i+l) * (z⁻¹^a)^l‖ ≤ ‖mu z (i+l)‖ := by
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
    err z a (X^(l+1)*P) = z^a * err z a (X^l*P) - LpolyLinear z (X^l*P) := by
  rw [sum_formula,sum_formula,l_shift,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_assoc,err_step hz];ring

theorem leading_err (hz : 1 < ‖z‖) (h : ℕ)
    (hp : ∀ l < h, LpolyLinear z (X^l*P) = 0) :
    Tendsto (fun a : ℕ ↦ (z^a)^(h+1)*err z a P) atTop (𝓝 (LpolyLinear z (X^h*P))) := by
  have he (a l : ℕ) (hl : l ≤ h) : err z a (X^l*P) = (z^a)^l * err z a P := by
    induction l with
    | zero => simp
    | succ l ih => rw [err_mul_X hz,hp l hl,sub_zero,ih (by omega),pow_succ',mul_assoc]
  have ht := (err_limit hz (X^(h+1)*P)).add_const (LpolyLinear z (X^h*P))
  rw [zero_add] at ht
  exact ht.congr (fun a ↦ by rw [err_mul_X hz,sub_add_cancel,he a h le_rfl,pow_succ',mul_assoc])

end Mersenne
