module
public import Mathlib

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped ComplexConjugate Real
def wave (t : ℝ) := Complex.exp ((t:ℂ)*(2*π*Complex.I))

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave,add_mul,Complex.exp_add]

theorem wave_nat (x : ℝ) (n : ℕ) : wave (n*x) = wave x ^ n := by
  simp [wave,mul_assoc,Complex.exp_nat_mul]

theorem wave_int (z : ℤ) : wave z = 1 := by
  simp [wave,Complex.exp_int_mul_two_pi_mul_I]

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [sub_eq_add_neg,wave_add]
  congr 1
  simp [wave,← Complex.exp_conj,map_ofNat]

theorem wave_small (x : ℝ) : |x - round x| ≤ ‖wave x - 1‖ := by
  let y := x - round x
  have he : wave x = wave y := by
    simp [y,wave_sub,wave_int]
  rw [he,wave,show (y:ℂ)*(2*π*Complex.I) = Complex.I*((2*π*y:ℝ):ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,show 2*π*y/2 = π*y by ring]
  have hp := Real.pi_pos
  have h : |y| ≤ 1/2 := abs_sub_round x
  have hs := Real.mul_le_sin (mul_nonneg hp.le (abs_nonneg y))
    (by nlinarith : π * |y| ≤ π/2)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  change |y| ≤ _
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy] at hs ⊢
    exact le_trans (by linarith : y ≤ 2 * Real.sin (π*y)) (le_abs_self _)
  · rw [abs_of_nonpos hy,mul_neg,mul_neg,Real.sin_neg] at hs
    rw [abs_of_nonpos hy]
    exact le_trans (by linarith : -y ≤ -(2 * Real.sin (π*y))) (neg_le_abs _)

theorem wave_vanish {q a b : ℕ} (hq : 0 < q) (hne : ¬ b ≡ a [MOD q]) (x : ℝ) :
    ∑ j ∈ range q, wave ((a-b:ℝ)*(j/q-x)) = 0 := by
  have hn : wave ((a-b:ℝ)/q) ≠ 1 := by
    intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
    have hp : (2*π*Complex.I:ℂ) ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    have he : (a-b:ℝ)/q = n := Complex.ofReal_injective (by
      rw [mul_right_cancel₀ hp hn]; simp)
    apply hne
    refine Nat.modEq_iff_dvd.mpr ⟨n,?_⟩
    rw [div_eq_iff (by positivity),mul_comm] at he
    exact_mod_cast he
  have hw : wave ((a-b:ℝ)/q)^q = 1 := by
    rw [← wave_nat,mul_div_cancel₀ _ (by positivity)]
    exact_mod_cast wave_int ((a:ℤ)-b)
  simp_rw [show ∀ j : ℕ, (a-b:ℝ)*(j/q-x) = j*((a-b:ℝ)/q) + -((a-b:ℝ)*x) by
    intro j; ring, wave_add,wave_nat]
  rw [← sum_mul,geom_sum_eq hn,hw,sub_self,zero_div,zero_mul]

end Subsum
