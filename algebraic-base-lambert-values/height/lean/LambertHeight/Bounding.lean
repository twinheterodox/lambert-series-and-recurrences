module

public import LambertHeight.Inverse

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Matrix LambertAlgebraic QZeta3.Generic
variable {z : ℂ} {r : ℝ} {K : ℕ}

theorem coeff_bound (hz : 1 < ‖z‖) (S : Finset ℕ) (k : ℕ) :
    ‖(∏ j ∈ S, LambertAlgebraic.factor z j).coeff k‖ ≤ (2:ℝ)^S.card := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty,Polynomial.coeff_one]
    split <;> simp
  | @insert a S h ih =>
    let P := ∏ j ∈ S, LambertAlgebraic.factor z j
    rw [prod_insert h,card_insert_of_notMem h,LambertAlgebraic.factor,sub_mul,one_mul,mul_assoc,
      coeff_sub,coeff_C_mul]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,pow_succ]
    have hx : ‖(X*P).coeff k‖ ≤ (2:ℝ)^S.card := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul];exact ih k
    have ht := mul_le_mul (show ‖z⁻¹^a‖ ≤ 1 by
      rw [norm_pow]; exact pow_le_one₀ (by positivity) (inv_small hz).le) hx (norm_nonneg _) zero_le_one
    rw [one_mul] at ht
    exact (add_le_add (ih k) ht).trans_eq (by ring)

theorem row_bound (hz : 1 < ‖z‖) (i j : Fin K) : ‖rows z K i j‖ ≤ (2:ℝ)^K := by
  apply (coeff_bound hz ((Icc 1 K).erase (i.val+1)) j.val).trans
  apply pow_le_pow_right₀ (by norm_num)
  simp only [card_erase_of_mem (member i),Nat.card_Icc];omega

theorem gap_pos (hr : 1 < r) : 0 < 1-r⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)

theorem separated (hr : 1 < r) (hz : r ≤ ‖z‖) {i j : ℕ} (h : i ≠ j) :
    1-r⁻¹ ≤ ‖1-(z⁻¹)^j*z^i‖ := by
  have h1 := hr.trans_le hz
  have hu : 0 < r := zero_lt_one.trans hr
  rw [inv_pow,← div_eq_inv_mul]
  rcases h.lt_or_gt with h|h
  · refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one,norm_div,norm_pow,norm_pow]
    apply sub_le_sub_left
    rw [div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ hu]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (by
      rw [← pow_succ];exact pow_le_pow_right₀ h1.le h)
  · rw [norm_sub_rev]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one,norm_div,norm_pow,norm_pow]
    have hl : r ≤ ‖z‖^i / ‖z‖^j := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (by
        rw [← pow_succ];exact pow_le_pow_right₀ h1.le h)
    have he := mul_inv_cancel₀ hu.ne'
    nlinarith [sq_nonneg (r-1),mul_nonneg (sub_nonneg.mpr hr.le) (gap_pos hr).le]

theorem linWeight_bound (hr : 1 < r) (hz : r ≤ ‖z‖) (i : Fin K) :
    ‖linWeight z K i‖ ≤ ((1-r⁻¹)⁻¹)^K := by
  have h := weight_identity (hr.trans_le hz) i
  have hp := gap_pos hr
  apply le_of_mul_le_mul_left _ (pow_pos hp K)
  rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
  conv_rhs => rw [← norm_one (α := ℂ),← h,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [omitFactor,eval_prod,norm_prod]
  let S := (Icc 1 K).erase (i.val+1)
  have hc : S.card ≤ K := by simp only [S,card_erase_of_mem (member i),Nat.card_Icc];omega
  have hu : 0 < r := zero_lt_one.trans hr
  refine (pow_le_pow_of_le_one hp.le (sub_le_self _ (by positivity)) hc).trans ?_
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ ↦ hp.le)
  intro j hj
  rw [LambertAlgebraic.factor,eval_sub,eval_mul,eval_C,eval_one,eval_X]
  exact separated hr hz (mem_erase.mp hj).1.symm

end LambertHeight
