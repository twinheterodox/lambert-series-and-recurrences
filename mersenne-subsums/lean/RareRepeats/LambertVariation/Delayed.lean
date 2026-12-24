module

public import RareRepeats.LambertVariation.Decay

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {K D H B N i j g : ℕ} {r : ℝ}

theorem price_lb (hN : 0 < N) (hB : 0 < B) (K : ℕ) :
    3*((K:ℝ)+3) ≤ priceTag N B K := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  refine mul_le_mul ?_ (le_self_pow₀ (by have := Nat.cast_nonneg (α:=ℝ) K;linarith)
    (by decide : 152 ≠ 0)) (by positivity) (by positivity)
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))
  linarith [one_le_exp_iff.mpr (by norm_num : (0:ℝ)≤2000)]

theorem cheap (hc : Cut K D H r) (hB : 0 < B)
    (hj : j = K+1+(i+1))
    (he : (g.divisors.card:ℝ) ≤ B*((j:ℝ)+1)^2 ∨
      H < j ∧ (g.divisors.card:ℝ) ≤ r*((j:ℝ)+1)^D) :
    (g.divisors.card:ℝ)^9 ≤ ((B:ℝ)*((j:ℝ)+1)^2)^9 * (3/2:ℝ)^i := by
  rcases he with he|⟨hl,he⟩
  · exact (pow_le_pow_left₀ (by positivity) he 9).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  · subst j
    refine (pow_le_pow_left₀ (by positivity) he 9).trans ((hc i hl).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)))
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB)
      (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))

theorem delayed (N : ℕ) (hj : j = K+1+(i+1))
    (hg : (g.divisors.card:ℝ)^9 ≤ ((B:ℝ)*((j:ℝ)+1)^2)^9 * (3/2:ℝ)^i) :
    Schedule.cap N j g * g.divisors.card ≤
      priceTag N B K * ((i:ℝ)+1)^152 * (3/2:ℝ)^i := by
  unfold Schedule.cap
  rw [mul_assoc _ (_^8),← pow_succ]
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  rw [← mul_assoc _ (_^9),mul_pow _ _ 9,← pow_mul _ 2 9,← mul_assoc _ ((B:ℝ)^9),
    mul_right_comm _ (((j:ℝ)+1)^134),mul_assoc _ (_^134),← pow_add]
  unfold priceTag
  rw [mul_assoc _ (_^152) (_^152),← mul_pow]
  subst j
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (time_shift K i) 152) (by positivity)) (by positivity)

end LambertVariation.Sieve
