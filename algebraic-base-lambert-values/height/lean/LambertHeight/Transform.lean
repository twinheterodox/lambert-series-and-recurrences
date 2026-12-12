module

public import LambertHeight.Bounding

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Matrix LambertAlgebraic QZeta3.Generic
variable {z : ℂ} {r : ℝ} {K : ℕ}

def baseGram (hz : 1 < ‖z‖) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ W hz K (X^(i.val+j.val))

def adjusted (hz : 1 < ‖z‖) (K : ℕ) (y : ℂ) :=
  inverseGram z K * baseGram hz K + (y-Z z) • (1 : Matrix (Fin K) (Fin K) ℂ)

theorem transform (hz : 1 < ‖z‖) (K : ℕ) (y : ℂ) :
    ‖(Delta z K).eval y‖ = ‖z‖ ^ QZeta3.eK K * ‖(adjusted hz K y).det‖ := by
  have he : (Delta z K).eval y = (hankelLin z K * adjusted hz K y).det := by
    rw [eval_det,adjusted,mul_add,← Matrix.mul_assoc,mul_eq_one_comm.mp (inverse_identity hz K),
      Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
    congr 1
    ext i j
    exact moment_change hz K (i.val+j.val) y
  rw [he,Matrix.det_mul,det_hankelLin_eq hz,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,
    one_pow,one_mul,norm_pow]

theorem outside_mass (hr : 1 < r) (hz : r ≤ ‖z‖) : mass z ≤ majorant r := by
  have hp := zero_lt_one.trans hr
  have h1 := hr.trans_le hz
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖r⁻¹‖ < 1 by rw [Real.norm_of_nonneg (by positivity)];exact inv_lt_one_of_one_lt₀ hr)).div_const
    (1-r⁻¹)
  have hi : ‖z⁻¹‖ ≤ r⁻¹ := by rw [norm_inv];exact inv_anti₀ hp hz
  refine (norm_summable h1).tsum_le_tsum (fun i ↦ (norm_mu_le h1 i).trans ?_) ht
  apply div_le_div₀ (by positivity) _ (gap_pos hr) (sub_le_sub_left hi 1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi i) (by positivity)

theorem mat_mul {a b : ℝ} {A B : Matrix (Fin K) (Fin K) ℂ}
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin K) :
    ‖(A*B) i j‖ ≤ (K:ℝ)*(a*b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le ..).trans ?_
  have he : (K:ℝ)*(a*b) = ∑ _k : Fin K, a*b := by simp
  rw [he]
  exact sum_le_sum fun k _ ↦ by
    rw [norm_mul]
    exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))

theorem inverse_bound (hr : 1 < r) (hz : r ≤ ‖z‖) (i j : Fin K) :
    ‖inverseGram z K i j‖ ≤ (8 * (1-r⁻¹)⁻¹)^K := by
  have hh := hr.trans_le hz
  have h1 (i j : Fin K) : ‖((rows z K)ᵀ * diagonal (linWeight z K)) i j‖ ≤
      2^K*((1-r⁻¹)⁻¹)^K := by
    rw [Matrix.mul_diagonal,Matrix.transpose_apply,norm_mul]
    exact mul_le_mul (row_bound hh j i) (linWeight_bound hr hz j) (norm_nonneg _) (by positivity)
  refine (mat_mul h1 (row_bound hh) i j).trans ?_
  have hp := gap_pos hr
  have hk : (K:ℝ) ≤ 2^K := by exact_mod_cast K.lt_two_pow_self.le
  refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
  rw [← mul_pow,← mul_pow,← mul_pow]
  ring

end LambertHeight
