module

public import LambertAlgebraic.Decay

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial Finset QZeta3.Generic
variable {z : ℂ} {r : ℝ} {K a k : ℕ}

theorem sep_lt (hr : 1 < r) {a b : ℕ} (ha : a < b) :
    r-1 ≤ r^b-r^a := by
  have ht := pow_le_pow_right₀ hr.le ha
  rw [pow_succ] at ht
  nlinarith [one_le_pow₀ hr.le (n := a)]

theorem sep (hz : 1 < ‖z‖) {a b : ℕ} (h : a ≠ b) :
    ‖z‖-1 ≤ ‖z^a-z^b‖ := by
  rcases h.lt_or_gt with h|h
  · rw [norm_sub_rev]
    exact (sep_lt hz h).trans (by simpa only [norm_pow] using norm_sub_norm_le (z^b) (z^a))
  · exact (sep_lt hz h).trans (by simpa only [norm_pow] using norm_sub_norm_le (z^a) (z^b))

def gap (r : ℝ) := 1+(r-1)⁻¹

theorem gap_ge (hr : 1 < r) : 1 ≤ gap r :=
  le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr hr.le))

theorem inv_deriv_le (hz : 1 < ‖z‖) (ha : a ∈ Icc 1 K) :
    ‖((derivative (F z K)).eval (z^a))⁻¹‖ ≤ gap ‖z‖ ^ K := by
  rw [split_F z ha,derivative_mul,eval_add,eval_mul,eval_mul,derivative_sub,derivative_X,
    derivative_C,sub_zero,eval_one,one_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  simp only [piece,eval_prod,eval_sub,eval_C,eval_X,norm_inv,norm_prod,← prod_inv_distrib]
  calc
    _ ≤ ∏ _j ∈ (Icc 1 K).erase a, gap ‖z‖ := by
      refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
      have hh := sep hz (mem_erase.mp hi).1.symm
      exact (inv_anti₀ (sub_pos.mpr hz) hh).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      rw [prod_const,card_erase_of_mem ha,Nat.card_Icc]
      exact pow_le_pow_right₀ (gap_ge hz) (by omega)

theorem norm_nrm (hz : 1 < ‖z‖) (K : ℕ) : ‖nrm z K‖ ≤ ‖z‖^(K^2) := by
  simp only [nrm,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply pow_le_pow_right₀ hz.le
  unfold QZeta3.AK
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 2)]
  nlinarith

theorem linear_bound (hz : 1 < ‖z‖) (hk : k ≤ 2*K) :
    ‖nrm z K * mLin z K k‖ ≤ (2*gap ‖z‖)^K * ‖z‖^(3*K^2) := by
  have hg := gap_ge hz
  have hu (a : ℕ) (ha : a ∈ Icc 1 K) :
      ‖res z K k a / z^a‖ ≤ ‖z‖^(2*K^2) * gap ‖z‖^K := by
    rw [norm_div,res,div_eq_mul_inv (z^(a*k)),norm_mul,norm_pow,norm_pow]
    refine (div_le_self (by positivity) (one_le_pow₀ hz.le)).trans ?_
    apply mul_le_mul _ (inv_deriv_le hz ha) (norm_nonneg _) (by positivity)
    apply pow_le_pow_right₀ hz.le
    exact (Nat.mul_le_mul (mem_Icc.mp ha).2 hk).trans_eq (by ring)
  have hv : ‖mLin z K k‖ ≤ (2:ℝ)^K * (‖z‖^(2*K^2) * gap ‖z‖^K) := by
    rw [mLin,norm_neg]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum hu).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast K.lt_two_pow_self.le) (by positivity)
  rw [norm_mul]
  refine (mul_le_mul (norm_nrm hz _) hv (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,show 3*K^2 = K^2+2*K^2 by ring,pow_add];ring

end LambertAlgebraic
