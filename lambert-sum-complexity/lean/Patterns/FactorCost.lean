module
public import Patterns.SampleCost

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Scales
open E257 Box Signal Prism Real
open scoped Classical
variable {A : Set ℕ} {k K b s c D a P l M n m : ℕ} {u v w t γ ν β δ θ ε : ℝ}

theorem factors (hw : 0 < w) (hw' : w*log 2 < β) (hb : β < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, (s:ℝ)+1 ≤ log k →
      ∀ y : ℕ, 0 < y → y ≤ top k → s*2^⌊w*log k⌋₊ + cutoff k β + Ω y ≤ k := by
  have hb0 : 0 < β := lt_trans (mul_pos hw (log_pos (by norm_num))) hw'
  filter_upwards [Finish.polynomial (sub_pos.mpr hw'),Finish.polynomial hb0,
    cutoff_size hb0 hb 1, eventually_ge_atTop (1:ℕ)] with k he hx hc hk s hs y hy hy'
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 := zero_lt_one.trans_le h
  have hl := log_nonneg h
  have h1 : (s:ℝ) ≤ (k:ℝ)^(β-w*log 2) := by
    have hl' := (log_le_iff_le_exp h0).mpr (by linarith : (k:ℝ) ≤ exp ((k:ℝ)^(β-w*log 2)))
    linarith
  have h2 : (2:ℝ)^⌊w*log k⌋₊ ≤ (k:ℝ)^(w*log 2) := by
    rw [Real.rpow_def_of_pos h0,← log_le_iff_le_exp (by positivity), log_pow]
    have hM := Nat.floor_le (by positivity : 0 ≤ w*log k)
    nlinarith [mul_le_mul_of_nonneg_right hM (log_nonneg (by norm_num : (1:ℝ)≤2))]
  have hc' : 1000*(k:ℝ)^β ≤ cutoff k β := Nat.le_ceil _
  have h3 : s*2^⌊w*log k⌋₊ ≤ cutoff k β := by
    have h4 := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← rpow_add h0, sub_add_cancel] at h4
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) (cutoff k β)] :
      (s:ℝ)*2^⌊w*log k⌋₊ ≤ cutoff k β)
  have h4 : Ω y ≤ cutoff k β := by
    have h5 : (2:ℝ)^Ω y ≤ ((k:ℝ)+1)*(k+2) := by
      exact_mod_cast (pow_Ω hy).trans hy'
    have h6 := log_le_log (by positivity : (0:ℝ)<2^Ω y)
      (h5.trans (show ((k:ℝ)+1)*(k+2) ≤ exp ((k:ℝ)^β)^2 by rw [sq]; gcongr; linarith))
    rw [log_pow,log_pow,log_exp] at h6
    push_cast at h6
    exact_mod_cast (by nlinarith [log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (Ω y)] :
      (Ω y:ℝ) ≤ cutoff k β)
  omega

theorem small_top (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (top k:ℝ) ≤ (k:ℝ)^((2:ℝ)+ε) := by
  filter_upwards [sep_power (show (2:ℝ) < 2+ε by linarith) (by norm_num : (0:ℝ)<6),
    eventually_ge_atTop (1:ℕ)] with k h hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ h
  unfold top
  push_cast
  rw [Real.rpow_two]
  nlinarith

end Scales

end Patterns
