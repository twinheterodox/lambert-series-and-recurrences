module

public import WeightedLucas.Series

@[expose] public section
noncomputable section
namespace WeightedLucas
open Polynomial QCatalan.Generic Finset
variable {z : ℂ}

open LambertAlgebraic (norm_base inv_small no_root)

/-- Divided tail of the generating series, after removing the first i terms. -/
def tail (z : ℂ) (i a : ℕ) : ℂ := ∑' l : ℕ, mu z (i+l) * (z⁻¹^a)^l

theorem tail_summable (hz : 1 < ‖z‖) (i a : ℕ) :
    Summable fun l : ℕ ↦ mu z (i+l) * (z⁻¹^a)^l := by
  have h : Summable fun l ↦ ‖mu z (i+l)‖ := by
    simpa [add_comm] using (summable_nat_add_iff i).mpr (norm_summable hz)
  apply Summable.of_norm_bounded h
  intro l
  rw [norm_mul,norm_pow,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (inv_small hz).le))

theorem tail_step (hz : 1 < ‖z‖) (i a : ℕ) :
    tail z i a = mu z i + z⁻¹^a * tail z (i+1) a := by
  rw [tail,(tail_summable hz i a).tsum_eq_zero_add,tail,← tsum_mul_left]
  simp only [add_zero,pow_zero,mul_one]
  congr 1
  exact tsum_congr fun l ↦ by rw [show i+(l+1)=i+1+l by omega,pow_succ];ring

theorem diff_term (hz : 1 < ‖z‖) (a l : ℕ) :
    mu z l * (z⁻¹^a)^l + mu z l * (z⁻¹^(a+2))^l =
      (l:ℂ) * (z⁻¹^(a+1))^l := by
  have he : 1 + (z⁻¹)^(2*l) ≠ 0 := by
    by_cases hl : l = 0
    · norm_num [hl]
    intro h
    have h' : (z⁻¹)^(2*l) = -1 := by linear_combination h
    have hs : ‖(z⁻¹)^(2*l)‖ < 1 := by
      rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (inv_small hz) (by omega)
    simp [h'] at hs
  rw [← mul_add,pow_add (z⁻¹) a 2,mul_pow,← pow_mul,← pow_mul,← mul_one_add,mu_eq hz l,
    mul_comm (z⁻¹^(a*l)),← mul_assoc,div_mul_cancel₀ _ he,pow_succ,mul_pow,← pow_mul]
  ring

theorem next_S (z : ℂ) (a : ℕ) :
    S z (2*(a+1)) = S z (2*a) + (-1)^a * g2 (z^(2*a+1)) := by
  rw [show 2*(a+1) = 2*a+1+1 by omega,S,sum_Icc_succ_top (by omega : 1 ≤ 2*a+1+1),
    sum_Icc_succ_top (by omega : 1 ≤ 2*a+1), S]
  simp [QCatalan.chi,show (2*a+1+1)%2 = 0 by omega,
    show (2*a+1)/2 = a by omega]

theorem tail_zero (hz : 1 < ‖z‖) (a : ℕ) :
    tail z 0 (2*a) = (-1)^a * (Z z - S z (2*a)) := by
  induction a with
  | zero => simp [tail,S,Z]
  | succ a ih =>
    have hv : ‖z⁻¹^(2*a+1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (inv_small hz) (by omega)
    have hd : tail z 0 (2*a) + tail z 0 (2*a+2) = g2 (z^(2*a+1)) := by
      rw [tail,tail,← (tail_summable hz 0 _).tsum_add (tail_summable hz 0 _)]
      simp only [zero_add,diff_term hz,tsum_coe_mul_geometric_of_norm_lt_one hv]
      have hb := norm_base hz
      have he : 1-(z^(2*a+1))⁻¹ = -(1-z^(2*a+1))/z^(2*a+1) := by field_simp;ring
      rw [inv_pow,he,g2]
      field_simp
    rw [ih] at hd
    rw [next_S,show 2*(a+1)=2*a+2 by omega,pow_succ]
    have h : ((-1:ℂ)^a)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
    linear_combination hd - g2 (z^(2*a+1))*h

end WeightedLucas
