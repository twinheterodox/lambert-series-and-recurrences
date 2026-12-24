module

public import RareRepeats.LambertVariation.Row

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real Filter Sieve
open scoped Classical

variable {f : ℕ → ℤ} {b a B d N : ℕ} (A : Sequence b f)

structure Scale (A : Sequence b f) (a B d N : ℕ) : Prop where
  digit : (2:ℝ) < (b:ℝ)^d
  denom : (A.L:ℝ) ≤ (b:ℝ)^d
  off : (A.C:ℝ)*a.divisors.card ≤ (b:ℝ)^d
  after : (A.C:ℝ) * priceTag N B (8*d) * slowPrice ≤ (b:ℝ)^(2*d)
  space : Schedule.cap N (8*d+1) 1 ≤ (2:ℝ)^d

theorem poly_tail (r : ℝ) (D : ℕ) :
    ∀ᶠ d : ℕ in atTop, r*(8*(d:ℝ)+3)^D ≤ (2:ℝ)^d := by
  filter_upwards [poly_small (|r| *11^D) D (by decide : 2 ≤ 2),eventually_ge_atTop 1] with d hd h1
  have h2 : (1:ℝ) ≤ d := by exact_mod_cast h1
  norm_num only [Nat.cast_ofNat] at hd
  rw [mul_assoc,← mul_pow] at hd
  exact le_trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
    (by linarith : 8*(d:ℝ)+3 ≤ 11*d) _) (by positivity) (by positivity)) hd.le

theorem scales (a B : ℕ) : ∀ᶠ d in atTop, ∀ N : ℕ, (N:ℝ)^266 ≤ (2:ℝ)^d →
    Scale A a B d N := by
  let r := A.C * (96*exp 2000) * (B:ℝ)^9 * slowPrice
  filter_upwards [poly_small 2 0 A.hb,poly_small (A.L:ℝ) 0 A.hb,
    poly_small ((A.C:ℝ)*a.divisors.card) 0 A.hb,poly_tail r 152,
    poly_tail ((96*exp 2000)^2) (134*2)] with d hd hl hc he hs N hn
  have hb : (2:ℝ) ≤ b := by exact_mod_cast A.hb
  simp only [pow_zero,mul_one] at hd hl hc
  refine ⟨hd,hl.le,hc.le,?_,?_⟩
  · have h1 : (N:ℝ)^133 ≤ (2:ℝ)^d := by
      by_cases h : N = 0
      · simp [h]
      exact le_trans (pow_le_pow_right₀
        (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N) (by decide : 133 ≤ 266)) hn
    have h2 := mul_le_mul he h1 (by positivity) (by positivity)
    rw [← pow_add,← two_mul] at h2
    refine le_trans ?_ (h2.trans (pow_le_pow_left₀ (by norm_num) hb _))
    unfold r priceTag
    push_cast
    exact le_of_eq (by ac_rfl)
  · simp only [Schedule.cap,Nat.divisors_one,card_singleton,Nat.cast_one,one_pow,mul_one]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ _ 2,mul_pow _ _ 2,← pow_mul _ 133,← pow_mul _ 134,
      mul_right_comm _ ((N:ℝ)^(133*2)),sq ((2:ℝ)^d)]
    refine mul_le_mul (le_trans ?_ hs) hn (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith

end LambertVariation
