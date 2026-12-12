module

public import LambertHeight.Transform
public import LambertAlgebraic.Cost

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Matrix LambertAlgebraic QZeta3.Generic
variable {z : ℂ} {r : ℝ} {K : ℕ}

def radiusCost (r : ℝ) := 1 + 16 * ((1-r⁻¹)⁻¹)^2

theorem above_one (r : ℝ) : 1 ≤ radiusCost r := by
  unfold radiusCost
  exact le_add_of_nonneg_right (by positivity)

theorem gram_bound (hr : 1 < r) (hz : r ≤ ‖z‖) (i j : Fin K) :
    ‖(inverseGram z K * baseGram (hr.trans_le hz) K) i j‖ ≤ majorant r * radiusCost r ^ K := by
  have h1 := hr.trans_le hz
  have hp := gap_pos hr
  have hm := outside_mass hr hz
  have ht : 0 ≤ majorant r := (mass_nonneg z).trans hm
  have hB (i j : Fin K) : ‖baseGram h1 K i j‖ ≤ majorant r * ((1-r⁻¹)⁻¹)^K := by
    refine (W_power h1 K (i.val+j.val)).trans (mul_le_mul hm ?_ (by
      have := sub_pos.mpr (inv_small h1); positivity) ht)
    have hi : ‖z⁻¹‖ ≤ r⁻¹ := by rw [norm_inv];exact inv_anti₀ (zero_lt_one.trans hr) hz
    have := sub_pos.mpr (inv_small h1)
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hp (sub_le_sub_left hi 1)) _
  have hk : (K:ℝ) ≤ 2^K := by exact_mod_cast K.lt_two_pow_self.le
  refine (mat_mul (inverse_bound hr hz) hB i j).trans
    ((mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_)
  calc
    _ = majorant r * (16 * ((1-r⁻¹)⁻¹)^2)^K := by
      rw [show (16:ℝ) = 2*8 by norm_num]
      simp only [mul_pow,sq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (le_add_of_nonneg_left zero_le_one) K) ht

theorem adjusted_bound (hr : 1 < r) (hz : r ≤ ‖z‖) (K : ℕ) (y : ℂ) :
    ‖(adjusted (hr.trans_le hz) K y).det‖ ≤
      (2*radiusCost r)^(K^2) * (2*majorant r + ‖y‖)^K := by
  have h1 := hr.trans_le hz
  have hm := outside_mass hr hz
  have ht : 0 ≤ majorant r := (mass_nonneg z).trans hm
  have hR := above_one r
  have hn := one_le_pow₀ hR (n := K)
  have hb : ∀ i j, ‖adjusted h1 K y i j‖ ≤
      ((2*majorant r + ‖y‖)*radiusCost r ^ K) * (1:ℝ) * 1 := by
    intro i j
    rw [adjusted,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_one,mul_one]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul]
    have hu : ‖(1 : Matrix (Fin K) (Fin K) ℂ) i j‖ ≤ 1 := by
      rw [Matrix.one_apply];split <;> simp
    have hv : ‖y-Z z‖ ≤ ‖y‖+majorant r := (norm_sub_le ..).trans (add_le_add_right
      ((z_le h1).trans hm) _)
    have hw := mul_le_mul hv (hu.trans hn) (norm_nonneg _) (by positivity)
    exact (add_le_add (gram_bound hr hz i j) hw).trans_eq (by ring)
  refine (det_scaled _ (w := fun _ ↦ 1) hb).trans ?_
  rw [prod_const_one,one_pow,mul_one,mul_pow,← pow_mul,← sq,mul_pow]
  exact (mul_le_mul_of_nonneg_right (fact_bound K) (by positivity)).trans_eq (by ring)

theorem exterior (hr : 1 < r) (hz : r ≤ ‖z‖) (K : ℕ) (y : ℂ) :
    ‖auxiliary K z y‖ ≤ ‖aeval z (cyclotomicClearing K)‖ *
      ((2*radiusCost r)^(K^2) * (2*majorant r + ‖y‖)^K) := by
  have h1 := hr.trans_le hz
  rw [auxiliary_eq K h1, norm_mul,transform h1,multiplier,norm_div,norm_pow,
    ← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (norm_base h1)))]
  exact mul_le_mul_of_nonneg_left (adjusted_bound hr hz K y) (norm_nonneg _)

end LambertHeight
