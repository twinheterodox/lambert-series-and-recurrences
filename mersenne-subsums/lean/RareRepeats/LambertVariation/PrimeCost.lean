module

public import RareRepeats.LambertVariation.Combine
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {R : ℕ} {S : Finset ℕ} {t : ℝ}

theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem log_prime {p : ℕ} (hp : Nat.Prime p) : (1:ℝ)/2 ≤ log p :=
  log_two_lower.trans (log_le_log (by norm_num) (by exact_mod_cast hp.two_le))

theorem prime_weight (n : ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, mark (n ≡ p-1 [MOD p]) * log (p:ℝ) ≤ log (n+1:ℕ) := by
  let T := S.filter (fun p => n ≡ p-1 [MOD p])
  have hs : T ⊆ (n+1).primeFactors := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have hp' := h p h1
    have hh := h2.add_right 1
    rw [Nat.sub_add_cancel hp'.one_le] at hh
    exact Nat.mem_primeFactors.mpr ⟨hp',Nat.modEq_zero_iff_dvd.mp
      (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))),by omega⟩
  have hd : (∏ p ∈ T, p) ∣ n+1 :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd _)
  have ht (p) (hp : p ∈ T) : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primeFactors.mp (hs hp)).1.pos
  calc
    _ = ∑ p ∈ T, log (p:ℝ) := by
      unfold T
      rw [sum_filter]
      exact sum_congr rfl fun p _ => by by_cases he : n ≡ p-1 [MOD p] <;> simp [he]
    _ = log (∏ p ∈ T, (p:ℝ)) := (log_prod fun p hp => (ht p hp).ne').symm
    _ ≤ _ := log_le_log (prod_pos ht) (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd (Nat.succ_pos _) hd)

/-- Count the prime divisors of each integer up to twice the cutoff. -/
theorem prime_band (ht : 0 < t) (h : ∀ p ∈ S,
    Nat.Prime p ∧ t/4 < log p ∧ log p ≤ t) :
    ∑ p ∈ S, 1/(p:ℝ) ≤ 16 := by
  by_cases hs : S = ∅
  · simp [hs]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
  have hl := (log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (h p hp).1.two_le : (2:ℝ) ≤ p)).trans (h p hp).2.2
  let R := 2*⌊exp t⌋₊
  have hr : 0 < R := Nat.mul_pos (by decide) (Nat.floor_pos.mpr (one_le_exp_iff.mpr ht.le))
  have hb : (R:ℝ) ≤ exp (2*t) := by
    have h' := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp hl
    rw [two_mul,exp_add]
    unfold R; push_cast
    exact mul_le_mul h' (Nat.floor_le (exp_pos _).le) (by positivity) (exp_pos _).le
  have hw : ∑ n ∈ range R, ∑ p ∈ S, mark (n ≡ p-1 [MOD p])*log (p:ℝ) ≤ (R:ℝ)*(2*t) := by
    rw [← nsmul_eq_mul,← card_range R,← sum_const,card_range]
    apply sum_le_sum
    intro n hn
    refine (prime_weight n (fun p hp => (h p hp).1)).trans ?_
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((show (↑(n+1:ℕ):ℝ) ≤ R by exact_mod_cast (show n+1 ≤ R from mem_range.mp hn)).trans hb)
  rw [sum_comm] at hw
  have ha : (∑ p ∈ S, 1/(p:ℝ)) * ((R:ℝ)*t/8) ≤ (R:ℝ)*(2*t) := by
    rw [sum_mul]
    refine le_trans (sum_le_sum ?_) hw
    intro p hp
    obtain ⟨h1,h2,h3⟩ := h p hp
    have h0 := h1.pos
    have hpR : 2*p ≤ R := Nat.mul_le_mul_left _ (Nat.le_floor
      ((log_le_iff_le_exp (by positivity)).mp h3))
    have hrp : (2:ℝ) ≤ R/(p:ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hpR)
    have h4 := (ap_bounds R (p-1) h0).1
    simp only [test,Pi.one_apply,mul_one] at h4
    rw [← sum_mul]
    have h5 := mul_le_mul (show R/(p:ℝ)/2 ≤ ∑ n ∈ range R, mark (n ≡ p-1 [MOD p]) by
      linarith) h2.le (by positivity) (sum_nonneg fun _ _ => mark_nn _)
    refine le_trans (le_of_eq ?_) h5
    ring
  exact (mul_le_mul_iff_left₀ (show (0:ℝ)<R*t/8 by positivity)).mp (by linarith)

end LambertVariation.Sieve
