module
public import Patterns.Spacing

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Scales
open E257 Box Signal Prism Real
open scoped Classical
variable {A : Set ℕ} {k K b s c D a P l M n m : ℕ} {u v w t γ ν β δ θ ε : ℝ}

def cutoff (k : ℕ) (β : ℝ) := ⌈1000*(k:ℝ)^β⌉₊

theorem cost_bound {x : ℝ} (hk : (k:ℝ)+2 ≤ x)
    (hx : 40000000000000 ≤ x) (hm : 1+Grid.Draw.mass b ≤ x) (hn : (n:ℝ) ≤ x^2) :
    (n:ℝ)*Trial.budget b n k ≤ x^36 := by
  have h1 : (1:ℝ) ≤ x := by linarith
  have h0 := zero_lt_one.trans_le h1
  have h2 : (k:ℝ)+1 ≤ x := by linarith
  have h3 : 3*((0:ℝ)+2) ≤ x := by linarith
  have := Grid.Draw.mass_pos b
  unfold Trial.budget Grid.Draw.price Sieve.meanBound
  push_cast
  calc
    _ ≤ x^2*(x*x^6*(x^2)^4*x^16*x+x*(x*(x^2)^4*x^10)) := by gcongr
    _ = x^34+x^22 := by ring
    _ ≤ x^34+x^34 := by gcongr; norm_num
    _ ≤ x^36 := by
      rw [show (36:ℕ)=34+2 by decide,pow_add,← two_mul,mul_comm (2:ℝ)]
      gcongr; nlinarith

theorem sample (hb : 0 < β) (b : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ s D, RowBudget k s D β →
      ∀ n : ℕ, 0 < n → n ≤ 2*bound k s D ^ s →
        (n:ℝ)*Trial.budget b n k < 2^cutoff k β := by
  filter_upwards [Finish.polynomial hb, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (1+Grid.Draw.mass b)),eventually_ge_atTop (40000000000000:ℕ)]
    with k hk hm ha s D d n _ hn
  have h : (40000000000000:ℝ) ≤ k := by exact_mod_cast ha
  have hn' : (n:ℝ) ≤ exp ((k:ℝ)^β)^2 := by
    refine le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 2*(bound k s D:ℝ)^s) ?_
    rw [sq]
    exact mul_le_mul (by linarith) d.pow_bound (by positivity) (by positivity)
  refine lt_of_le_of_lt (cost_bound hk (by linarith) (by linarith) hn') ?_
  rw [← exp_nat_mul,← log_lt_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  have h0 : 0 < (k:ℝ) := by linarith
  have hc : 1000*(k:ℝ)^β ≤ cutoff k β := Nat.le_ceil _
  push_cast
  nlinarith [log_two_gt_d9, rpow_pos_of_pos h0 β]

theorem cutoff_size (hb : 0 < β) (hb' : β < 1) (a : ℕ) :
    ∀ᶠ k : ℕ in atTop, a ≤ cutoff k β ∧ 8*(cutoff k β+1) ≤ k := by
  filter_upwards [sep_power hb (by positivity : (0:ℝ)<a+1),
    sep_power hb' (by norm_num : (0:ℝ)<10000), eventually_ge_atTop (1:ℕ)] with k h h' hk
  rw [rpow_zero,mul_one] at h
  rw [rpow_one] at h'
  have hc : 1000*(k:ℝ)^β ≤ cutoff k β := Nat.le_ceil _
  have hc' : (cutoff k β:ℝ) < 1000*(k:ℝ)^β+1 := Nat.ceil_lt_add_one (by positivity)
  exact_mod_cast (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a] :
    (a:ℝ) ≤ cutoff k β ∧ 8*((cutoff k β:ℝ)+1) ≤ k)

end Scales

end Patterns
