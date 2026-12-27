module
public import Patterns.WordBound
public import Patterns.SignedResult

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Scales
open E257 Box Signal Prism Real
open scoped Classical
variable {A : Set ℕ} {k K b s c D a P l M n m : ℕ} {u v w t γ ν β δ θ ε : ℝ}

lemma eventually_log (h : 0 < v) (x : ℝ) :
    ∀ᶠ k : ℕ in atTop, x ≤ v*log k :=
  (logNat.const_mul_atTop h).eventually (eventually_ge_atTop x)

theorem free (hb : β < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ s D, RowBudget k s D β → 2*(D*places k+1) ≤ k := by
  filter_upwards [sep_power hb (by norm_num : (0:ℝ)<4),logNat.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (4:ℕ)] with k hk hL h s D d
  have hstep : (places k:ℝ) ≤ (stepExp k:ℝ)^(s+1) := by
    exact_mod_cast (le_trans (show places k ≤ stepExp k by unfold stepExp; omega)
      (Nat.le_self_pow (by omega : s+1 ≠ 0) (stepExp k)))
  have h1 : (D:ℝ)*places k ≤ (k:ℝ)^β := by
    apply le_trans _ d.budget
    rw [log_bound d.large]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp : 1 ≤ (s:ℝ)+1))
    exact mul_le_mul_of_nonneg_left (hstep.trans (le_mul_of_one_le_right (by positivity) hL))
      (by positivity)
  rw [rpow_one] at hk
  have h2 : 4*(D*places k) ≤ k := by exact_mod_cast (by linarith : 4*((D:ℝ)*places k) ≤ k)
  omega

theorem feasible (ht : 0 < t) (ht' : 2*t*log 2 < 1) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ k : ℕ in atTop, Feasible k ⌊t*log k⌋₊ u := by
  let x := u^2*t
  have hx : 0 < x/2 := by unfold x; positivity
  filter_upwards [eventually_log ht 2,subpower (γ:=1) zero_lt_one hx,
    sep_power (show x/2 < x by linarith) (by norm_num : (0:ℝ)<32),
    eventually_ge_atTop (1:ℕ)] with k hk hp hs h
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast h
  have h2 := log_nonneg h1
  have h0 := zero_lt_one.trans_le h1
  let c := ⌊t*log k⌋₊
  have hc : (c:ℝ) ≤ t*log k := Nat.floor_le (by positivity)
  have hl : t*log k < (c:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨?_,hu,hu',?_⟩
  · have hy : (k:ℝ) ≤ (2:ℝ)^(Nat.clog 2 (k+1)) := by
      exact_mod_cast (Nat.le_succ k).trans (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _)
    have hz := log_le_log h0 hy
    rw [log_pow] at hz
    have hc' : 2*(c:ℝ) ≤ Nat.clog 2 (k+1) := by
      apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
      nlinarith [mul_le_mul_of_nonneg_right ht'.le h2,
        mul_le_mul_of_nonneg_right hc (log_nonneg (by norm_num : (1:ℝ)≤2))]
    have : 2*c ≤ Nat.clog 2 (k+1) := by exact_mod_cast hc'
    change 2*c ≤ 100*Nat.clog 2 (k+1)
    omega
  · have hpl := (hp 0 (by simp)).2
    have h4 : 16*((places k:ℝ)+1) ≤ (k:ℝ)^x := by
      linarith [one_le_rpow h1 hx.le]
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    refine h4.trans ?_
    rw [Real.rpow_def_of_pos h0]
    apply exp_le_exp.mpr
    change log k*(u^2*t) ≤ 2*u^2*c
    nlinarith [mul_le_mul_of_nonneg_left
      (show t*log k ≤ 2*c by linarith) (sq_nonneg u)]

theorem margin (hv : 0 < v) (hv' : v < w) (hw : w*log 2 < 1) :
    ∃ u, ∀ᶠ k : ℕ in atTop, ∃ c,
      Margin k c ⌈v*log k⌉₊ ⌊w*log k⌋₊ u := by
  let t := (v+w)/4
  have ht : 0 < t := by unfold t; linarith
  have ht' : 2*t*log 2 < 1 := by
    nlinarith [show 2*t < w by unfold t; linarith, log_pos (by norm_num : (1:ℝ)<2)]
  let u := min 1 ((w-v)/(32*t))
  have hu : 0 < u := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hur : u*(32*t) ≤ w-v := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hL : 0 < 2*t-8*u*t-v := by
    have ht0 : 4*t=v+w := by unfold t; ring
    linarith
  have hU : 0 < w-(2*t+8*u*t) := by
    have ht0 : 4*t=v+w := by unfold t; ring
    linarith
  refine ⟨u,?_⟩
  filter_upwards [feasible ht ht' hu (min_le_left _ _),eventually_log hL 6,
    eventually_log hU 6,logNat.eventually (eventually_ge_atTop 0)] with k hf h1 h2 hk
  let c := ⌊t*log k⌋₊
  have hc : (c:ℝ) ≤ t*log k := Nat.floor_le (by positivity)
  have hl : t*log k < (c:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := mul_le_mul_of_nonneg_left hc hu.le
  refine ⟨c,hf,?_,?_⟩
  · linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ v*log k)]
  · linarith [Nat.lt_floor_add_one (w*log k)]

end Scales

end Patterns
