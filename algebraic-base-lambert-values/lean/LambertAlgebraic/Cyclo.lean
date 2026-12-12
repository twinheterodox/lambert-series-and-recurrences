module

public import LambertAlgebraic.Integral
public import LambertAlgebraic.Series
public import QZeta3.DenominatorSieve

/- Adapted from QZeta3.CyclotomicBounds. Here the base may be complex and
   the error depends only on the radius, which need not be at least two. -/
@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial Finset QZeta3 QZeta3.Generic
variable {z : ℂ}

def phi (z : ℂ) (d : ℕ) : ℂ := aeval z (cyclotomic d ℤ)

theorem phi_prod (z : ℂ) (n : ℕ) (hn : 0 < n) :
    ∏ d ∈ n.divisors, phi z d = z^n - 1 := by
  simp only [phi,← map_prod,prod_cyclotomic_eq_X_pow_sub_one hn,map_sub,map_one,map_pow,aeval_X]

theorem phi_ne (hz : 1 < ‖z‖) (d : ℕ) (hd : 0 < d) : phi z d ≠ 0 := by
  have h : ∏ i ∈ d.divisors, phi z i ≠ 0 := by
    rw [phi_prod z d hd];exact sub_ne_zero.mpr (no_root hz hd)
  exact (prod_ne_zero_iff.mp h) d (Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩)

theorem phi_error (hz : 1 < ‖z‖) (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (Real.log ‖phi z d‖ - (Nat.totient d : ℝ)*Real.log ‖z‖) =
      Real.log ‖1 - (z⁻¹)^n‖ := by
  have hs : (∑ d ∈ n.divisors, (Nat.totient d : ℝ)) = n := by exact_mod_cast Nat.sum_totient n
  rw [sum_sub_distrib,← sum_mul,hs,← Real.log_pow,
    ← Real.log_prod (fun i hi ↦ norm_ne_zero_iff.mpr (phi_ne hz i (Nat.pos_of_mem_divisors hi))),
    ← norm_prod,phi_prod z n hn,← norm_pow,
    ← Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (no_root hz hn)))
      (norm_ne_zero_iff.mpr (pow_ne_zero _ (norm_base hz))),← norm_div,
    sub_div,div_self (pow_ne_zero _ (norm_base hz)),one_div,inv_pow]

theorem log_error (hz : 1 < ‖z‖) (a : ℕ) (ha : 0 < a) :
    |Real.log ‖1 - (z⁻¹)^a‖| ≤ (1-‖z⁻¹‖)⁻¹ * ‖z⁻¹‖^a := by
  let x := ‖z⁻¹‖^a
  let y := ‖1-(z⁻¹)^a‖
  have hx : x ≤ ‖z⁻¹‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg _) (inv_small hz).le ha
  have hp := sub_pos.mpr (inv_small hz)
  have hy : 1-x ≤ y := by
    simpa [x,y] using norm_sub_norm_le (1:ℂ) (z⁻¹^a)
  have hy' : y ≤ 1+x := by simpa [x,y] using norm_sub_le (1:ℂ) (z⁻¹^a)
  have hx' : 0 ≤ x := by unfold x;positivity
  have hpos : 0 < y := by linarith
  have hr : 1 ≤ (1-‖z⁻¹‖)⁻¹ := (one_le_inv₀ hp).mpr (by linarith [norm_nonneg (z⁻¹)])
  apply abs_le.mpr
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)
    have hb : y⁻¹ ≤ 1+(1-‖z⁻¹‖)⁻¹*x := by
      rw [inv_le_iff_one_le_mul₀ hpos,add_mul,one_mul,mul_right_comm _ x]
      have hu : 1 ≤ (1-‖z⁻¹‖)⁻¹*y := by
        rw [inv_mul_eq_div,one_le_div hp];linarith
      linarith [mul_le_mul_of_nonneg_right hu hx']
    linarith
  · exact (Real.log_le_sub_one_of_pos hpos).trans
      (show y-1 ≤ (1-‖z⁻¹‖)⁻¹*x by linarith [mul_le_mul_of_nonneg_right hr hx'])

theorem phi_bound (hz : 1 < ‖z‖) (d : ℕ) (hd : 0 < d) :
    Real.log ‖phi z d‖ ≤ (Nat.totient d : ℝ)*Real.log ‖z‖ + ((1-‖z⁻¹‖)⁻¹)^2 := by
  have hm := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (phi_error hz)) d hd
  rw [← sub_le_iff_le_add',← hm,Nat.sum_divisorsAntidiagonal'
    (fun a b ↦ (ArithmeticFunction.moebius a : ℝ) * Real.log ‖1 - z⁻¹^b‖)]
  have hp := sub_pos.mpr (inv_small hz)
  rw [sq]
  have hsum := hasSum_geometric_of_lt_one (norm_nonneg _) (inv_small hz)
  have hh := hsum.summable.sum_le_tsum d.divisors (fun i _ ↦ pow_nonneg (norm_nonneg _) i)
  rw [hsum.tsum_eq] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp.le))
  rw [mul_sum]
  refine sum_le_sum fun a ha ↦ (le_abs_self _).trans ?_
  rw [abs_mul]
  have hmu : |(ArithmeticFunction.moebius (d/a) : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d/a))
  exact (mul_le_of_le_one_left (abs_nonneg _) hmu).trans (log_error hz a (Nat.pos_of_mem_divisors ha))

end LambertAlgebraic
