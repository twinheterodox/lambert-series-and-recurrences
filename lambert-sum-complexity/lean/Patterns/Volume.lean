module
public import Patterns.FactorCost

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open Real

def B (θ : ℝ) (k : ℕ) := ⌈exp (θ*(log k*√(log k)))⌉₊

namespace Scales
open E257 Box Signal Prism Real
open scoped Classical
variable {A : Set ℕ} {k K b s c D a P l M n m : ℕ} {u v w t γ ν β δ θ ε : ℝ}

def limit (k s : ℕ) (θ : ℝ) :=
  k^100 * (B θ k + k^((s+1)/2)*B (θ/2) k)

theorem ceil_estimate (ht : 0 ≤ θ) (h : 2 ≤ k) :
    (B θ k:ℝ) ≤ exp ((1+θ*√(log k))*log k) := by
  have h1 : (2:ℝ) ≤ k := by exact_mod_cast h
  have h0 : (0:ℝ) < k := by linarith
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  rw [add_mul,one_mul,exp_add,exp_log h0,mul_assoc, mul_comm (√(log k))]
  have h2 : 1 ≤ exp (θ*(log k*√(log k))) := one_le_exp (by positivity)
  exact le_trans (Nat.ceil_lt_add_one (exp_pos _).le).le (by nlinarith)

theorem volume (hk : 2 ≤ k) (hs : (s:ℝ)+1 ≤ log k) (ht : 0 < θ)
    (ha : θ*√(log k) ≤ s) :
    ((k*4^s*limit k s θ:ℕ):ℝ) ≤ exp ((110+((s:ℝ)+θ*√(log k))/2)*log k) := by
  have h1 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have hl : 0 ≤ log k := log_nonneg (by linarith)
  let x := ((s:ℝ)+θ*√(log k))/2
  have h4 : (4:ℝ)^s ≤ (k:ℝ)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [show (4:ℝ)=2^2 by norm_num,log_pow,log_pow,log_pow]
    push_cast
    nlinarith [log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) s]
  have hA : (B θ k:ℝ) ≤ exp ((2+x)*log k) := by
    refine (ceil_estimate ht.le hk).trans (exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by unfold x; linarith) hl
  have hB : (k:ℝ)^((s+1)/2)*(B (θ/2) k:ℝ) ≤ exp ((2+x)*log k) := by
    refine (mul_le_mul_of_nonneg_left (ceil_estimate (by positivity : 0 ≤ θ/2) hk)
      (by positivity : 0 ≤ (k:ℝ)^((s+1)/2))).trans ?_
    rw [show (k:ℝ)^((s+1)/2) = exp (((s+1)/2:ℕ)*log k) by rw [exp_nat_mul,exp_log h0],
      ← exp_add,exp_le_exp,← add_mul]
    have hh : (2:ℝ)*((↑((s+1)/2:ℕ)):ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast (by omega : 2*((s+1)/2) ≤ s+1)
    exact mul_le_mul_of_nonneg_right (by unfold x; linarith) hl
  unfold limit
  push_cast
  calc
    _ ≤ (k:ℝ)*k^2*(k^100*(k*exp ((2+x)*log k))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left ((add_le_add hA hB).trans (by
        rw [← two_mul]; gcongr)) (by positivity)
    _ = (k:ℝ)^104*exp ((2+x)*log k) := by ring
    _ ≤ _ := by
      rw [show (k:ℝ)^104 = exp (((104:ℕ):ℝ)*log k) by rw [exp_nat_mul,exp_log h0],
        ← exp_add,exp_le_exp,← add_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by unfold x; linarith) hl

end Scales

end Patterns
