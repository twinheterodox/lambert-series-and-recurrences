module

public import LambertHeight.Sieve

@[expose] public section
noncomputable section
namespace LambertHeight.Sieve
open Finset

def estimate (t C k m n : ℝ) :=
  k^2/4 * (t*m+C) - (3*k+2)*(t*m^2/2-3*m*C) + 97/16*(t*m^3/3+3*m^2*C) +
    (5*k+3)*(t*n^2/2+3*n*C) - 5*(t*n^3/3-3*n^2*C)

theorem rounded {t C : ℝ} (ht : |t| ≤ C) (K : ℕ) :
    estimate t C K (↑(K/2:ℕ)+1) (K+1) ≤ 107/128*t*K^3 + 500*C*(K+1)^2 := by
  have hr : K % 2 < 2 := Nat.mod_lt K (by norm_num)
  have hK : (K : ℝ) = 2*(K/2 : ℕ)+(K%2 : ℕ) :=
    by exact_mod_cast (show K=2*(K/2)+K%2 by omega)
  have hq : (0 : ℝ) ≤ (K/2 : ℕ) := by positivity
  have hu := abs_le.mp ht
  have hc := (abs_nonneg t).trans ht
  have hq' := sq_nonneg (↑(K/2:ℕ):ℝ)
  unfold estimate
  rw [hK]
  interval_cases h : K%2 <;> norm_num [h] <;>
    linarith only [hu, hc,mul_le_mul_of_nonneg_right hu.1 hq,mul_le_mul_of_nonneg_right hu.2 hq,
      mul_le_mul_of_nonneg_right hu.1 hq',mul_le_mul_of_nonneg_right hu.2 hq',
      mul_nonneg hc hq,mul_nonneg hc hq']

end LambertHeight.Sieve
