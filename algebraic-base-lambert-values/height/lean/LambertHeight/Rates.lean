module

public import LambertHeight.Sharp

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial LambertAlgebraic QZeta3.Generic Finset Real
variable {z : ℂ} {a δ : ℝ}

theorem exterior_growth (ha : gamma < a) (hz : 1 < ‖z‖) (y : ℂ) :
    Growth (fun K ↦ auxiliary K z y) (a * log ‖z‖) := by
  obtain ⟨c,hc⟩ := sharp_clearing ha hz
  let R := 2*radiusCost ‖z‖
  let B := 2*majorant ‖z‖ + ‖y‖ + 1
  have hm := (mass_nonneg z).trans (outside_mass hz le_rfl)
  have hR : 0 < R := by unfold R; have := above_one ‖z‖; positivity
  have hb : 1 ≤ B := by unfold B; linarith [norm_nonneg y]
  have hB := zero_lt_one.trans_le hb
  refine ⟨c,log R+log B,fun K hK ↦ ?_⟩
  have hp := norm_pos_iff.mpr (clearing_ne hz K)
  refine (exterior hz le_rfl K y).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) K)
    (by positivity)) hp.le).trans ?_
  change ‖aeval z (cyclotomicClearing K)‖ * (R^(K^2)*B^K) ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_mul hp.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_pow]
  unfold exponent
  have h : (K:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) K
  linarith [hc K hK z rfl,mul_le_mul_of_nonneg_right h (log_nonneg hb)]

theorem point_growth (ha : gamma < a) (hd : 0 < δ) (z y : ℂ) :
    Growth (fun K ↦ auxiliary K z y) (a*log (max 1 ‖z‖)+δ) := by
  rcases le_or_gt ‖z‖ 1 with h|h
  · rw [max_eq_left h,log_one,mul_zero,zero_add]
    have hr : 1 < Real.exp (δ/4) := one_lt_exp_iff.mpr (by positivity)
    apply (disk_bound hr h y).weaken
    rw [log_exp]
    linarith
  rw [max_eq_right h.le]
  exact (exterior_growth ha h y).weaken (le_add_of_nonneg_right hd.le)

def cap (g : ℤ[X]) (K : ℕ) := (cyclotomicClearing K).natDegree + g.natDegree*K

theorem leading_growth (ha : gamma < a) {x : ℂ} (hx : 1 ≤ ‖x‖) (g : ℤ[X]) :
    Growth (fun K ↦ x ^ cap g K) (a*log ‖x‖) := by
  obtain ⟨c,_,hc⟩ := sharp ha
  have hp := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  refine ⟨c*log ‖x‖,g.natDegree*log ‖x‖,fun K hK ↦ ?_⟩
  rw [norm_pow,← log_le_iff_le_exp (by positivity),log_pow,cap,Nat.cast_add,Nat.cast_mul]
  unfold exponent
  have hh : (K:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) K
  linarith [mul_le_mul_of_nonneg_right ((degree_bound K).trans (hc K hK)) hl,
    mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg (α := ℝ) g.natDegree) hl)]

theorem product_growth {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℂ) (cost : ι → ℝ)
    (h : ∀ i ∈ s, Growth (F i) (cost i)) :
    Growth (fun K ↦ ∏ i ∈ s, F i K) (∑ i ∈ s, cost i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ _ ↦ by simp [exponent]⟩
  | @insert i s hi ih =>
    have ht := (h i (mem_insert_self ..)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))
    simpa only [prod_insert hi,sum_insert hi] using ht

end LambertHeight
