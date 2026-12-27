module
public import Patterns.Volume

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Scales
open E257 Box Signal Prism Real
open scoped Classical
variable {A : Set ℕ} {k K b s c D a P l M n m : ℕ} {u v w t γ ν β δ θ ε : ℝ}

theorem parameters (ht : 0 < θ) (ht' : θ < critical) :
    ∃ γ v w β : ℝ, 0 < γ ∧ 0 < v ∧ v < w ∧ w*log 2 < β ∧
      log 2/2*γ^2 < β ∧ β < 1 ∧ θ < γ*(2*v*log 2-1) := by
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨γ,hg,hg'⟩ := exists_between ht'
  have hg0 := ht.trans hg
  have hg1 : log 2/2*γ^2 < 1 := by
    have : γ^2 < 2/log 2 := by
      rw [← sq_sqrt (by positivity : (0:ℝ) ≤ 2/log 2)]
      exact pow_lt_pow_left₀ hg' hg0.le (by decide)
    linarith [(lt_div_iff₀ h2).mp this]
  obtain ⟨x,hx,hx'⟩ := exists_between (show (θ/γ+1)/2 < 1 by
    linarith [(div_lt_one hg0).mpr hg])
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  obtain ⟨β,hb,hb'⟩ := exists_between (max_lt hy' hg1)
  refine ⟨γ,x/log 2,y/log 2,β,hg0,div_pos (lt_trans (by positivity) hx) h2,
    div_lt_div_of_pos_right hy h2,by rw [div_mul_cancel₀ _ h2.ne']; exact (max_lt_iff.mp hb).1,
    (max_lt_iff.mp hb).2,hb',?_⟩
  rw [mul_assoc (2:ℝ),div_mul_cancel₀ _ h2.ne',mul_comm γ]
  exact (div_lt_iff₀ hg0).mp (by linarith)

theorem volume_lt (ht : 0 < θ) (hg : 0 < γ) (hd : θ < γ*(2*v*log 2-1))
    (hv : v*log 2 < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, γ*√(log k) < (s:ℝ)+1 → (s:ℝ)+1 ≤ log k →
      k*4^s*limit k s θ < (2^⌈v*log k⌉₊)^s := by
  let d := 2*v*log 2-1
  have hd' : 0 < d := pos_of_mul_pos_right (ht.trans hd) hg.le
  have hd1 : d < 1 := by unfold d; linarith
  have hh : 0 < γ*d-θ := sub_pos.mpr hd
  filter_upwards [((tendsto_sqrt_atTop.comp logNat).const_mul_atTop hh).eventually
    (eventually_gt_atTop 222),eventually_ge_atTop (2:ℕ)] with k hx hk s hs hs'
  change 222 < (γ*d-θ)*√(log k) at hx
  have h₁ := mul_lt_mul_of_pos_left hs hd'
  have h₂ : 220+θ*√(log k) < (s:ℝ)*d := by linarith
  have ha : θ*√(log k) ≤ s := by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have h0 : (1:ℝ)<k := by exact_mod_cast (by omega : 1 < k)
  have hl := log_pos h0
  have h3 : 110+((s:ℝ)+θ*√(log k))/2 < (s:ℝ)*(v*log 2) := by
    unfold d at h₂; linarith
  suffices ((k*4^s*limit k s θ:ℕ):ℝ) < ((2:ℝ)^⌈v*log k⌉₊)^s by exact_mod_cast this
  refine lt_of_le_of_lt (volume hk hs' ht ha) ?_
  rw [← log_lt_log_iff (exp_pos _) (by positivity),log_exp,log_pow,log_pow]
  refine (mul_lt_mul_of_pos_right h3 hl).trans_le ?_
  rw [mul_assoc, mul_right_comm v]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by
    exact log_nonneg (by norm_num))) (by positivity)

end Scales

end Patterns
