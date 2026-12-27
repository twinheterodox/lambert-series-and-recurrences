module
public import Subsum.Layout

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter Topology
variable {D d c K : ℕ}

theorem linear_exp (c : ℕ) : ∀ᶠ d : ℕ in atTop, c*d ≤ 2^d := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).const_mul
    (c:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with d hd
  rw [pow_one,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hd
  exact_mod_cast hd.le

theorem growth_control (hc : 0 < c) : ∀ᶠ d : ℕ in atTop, ∀ m N : ℕ,
    2*(120*(c*d)) ≤ m → N ≤ 2^(c*d) →
      ∃ C ≤ (2:ℝ)^d, Control (rel m (120*(c*d)) N) C := by
  let a : ℝ := 1/(246*c)
  let x := (2:ℝ)^(-a)
  have ha : 0 < a := by unfold a; positivity
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨C,hC,hs⟩ := sparse ha hx hx'
  have he : (1:ℝ) < 2^((1:ℝ)/2) := Real.one_lt_rpow (by norm_num) (by norm_num)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt he).eventually (eventually_ge_atTop C)]
    with d hd m N hm hn
  refine ⟨_,?_,hs m _ N hm⟩
  rw [loss]
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (N:ℝ) ≤ 2^(c*d) by exact_mod_cast hn)
      (by positivity : 0 ≤ 3*a)) (pow_pos hx _).le) hd hC.le (by positivity)) ?_
  unfold x
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  conv_rhs => rw [← Real.rpow_natCast]
  apply le_of_eq
  congr 1
  push_cast
  unfold a
  field_simp
  ring

def level (K D : ℕ) := Nat.log 2 D / K

theorem level_top (hk : 0 < K) : Tendsto (level K) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^(n*K))] with D hd
  exact (Nat.le_div_iff_mul_le hk).mpr (Nat.le_log_of_pow_le (by decide) hd)

theorem band_range (hk : 0 < K) (hD : 0 < D) (hd : level K D = d) :
    2^(K*d) ≤ D ∧ D < 2^(K*(d+1)) := by
  subst d
  exact ⟨Nat.pow_le_of_le_log hD.ne' (Nat.mul_div_le ..),
    Nat.lt_pow_of_log_lt (by decide) (Nat.lt_mul_div_succ (hb:=hk) ..)⟩

end Subsum
