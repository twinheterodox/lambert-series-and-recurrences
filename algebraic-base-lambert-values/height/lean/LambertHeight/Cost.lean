module

public import LambertHeight.Weighted
public import LambertHeight.Moments
public import LambertHeight.Rounding

@[expose] public section
noncomputable section
namespace LambertHeight
open QZeta3 Finset Real Filter
open scoped Topology

def cubic (K : ℕ) : ℝ := ∑ d ∈ Icc 1 K, (cApp K d:ℝ) * d.totient

namespace Sieve

theorem upper (P : Primes) : ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℕ,
    cubic K ≤ 107/128*density P*K^3 + 500*C*(K+1)^2 := by
  obtain ⟨C,hC,hd,he⟩ := bounded P
  refine ⟨C,hC,fun K ↦ ?_⟩
  have hs := weighted_sum_cApp_totient_sieve P K
  rw [weighted_sieve_low_sum, weighted_sieve_high_sum, weighted_sieve_high_sum] at hs
  let M := K/2+1
  let N := K+1
  have hm0 := (abs_le.mp (he M)).2
  have hm1 := (abs_le.mp (first hd he M)).1
  have hm2 := (abs_le.mp (second hd he M)).2
  have hn1 := (abs_le.mp (first hd he N)).2
  have hn2 := (abs_le.mp (second hd he N)).1
  have hm0' := mul_le_mul_of_nonneg_left hm0 (show (0 : ℝ) ≤ (K : ℝ)^2/4 by positivity)
  have hm1' := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ 3*K+2 by positivity)
  have hm2' := mul_le_mul_of_nonneg_left hm2 (show (0 : ℝ) ≤ 97/16 by positivity)
  have hn1' := mul_le_mul_of_nonneg_left hn1 (show (0 : ℝ) ≤ 5*K+3 by positivity)
  have hn2' := mul_le_mul_of_nonneg_left hn2 (show (0 : ℝ) ≤ 5 by positivity)
  refine le_trans ?_ (rounded hd K)
  change cubic K ≤ estimate (density P) C K (↑(K/2:ℕ)+1) (K+1)
  rw [← Nat.cast_succ,← Nat.cast_succ]
  unfold cubic estimate
  dsimp only [err,M1,M2,M,N] at hm0' hm1' hm2' hn1' hn2'
  linarith only [hs, hm0', hm1', hm2', hn1', hn2']

end Sieve

def gamma := 321/(64*π^2)

theorem sharp {a : ℝ} (ha : gamma < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, 2 ≤ K →
      cubic K ≤ a*(K:ℝ)^3+c*(K:ℝ)^2*log K := by
  have hlim : Tendsto (fun P ↦ 107/128 * Sieve.density P) atTop (𝓝 gamma) := by
    convert (Sieve.density_lim.const_mul (107/128)) using 2
    unfold gamma
    ring
  obtain ⟨P,hP⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
  change 107/128 * Sieve.density P < a at hP
  obtain ⟨C,hC,h⟩ := Sieve.upper P
  have hl : 0 < log 2 := log_pos one_lt_two
  refine ⟨2000*C/log 2,by positivity,fun K hK ↦ ?_⟩
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  refine (h K).trans (add_le_add (mul_le_mul_of_nonneg_right hP.le (by positivity)) ?_)
  calc
    _ ≤ 500*C*(2*(K:ℝ))^2 := by gcongr;linarith
    _ = 2000*C/log 2 * (K:ℝ)^2 * log 2 := by field_simp;ring
    _ ≤ _ := by gcongr

end LambertHeight
