module

public import LambertHeight.Sieve

@[expose] public section
noncomputable section
namespace LambertHeight.Sieve
open Finset

theorem periodic (P : Primes) (n : ℕ) : w P (period P+n) = w P n := by
  exact prod_congr rfl fun p hp ↦ by simp only [Nat.dvd_add_right (period_dvd.mp (dvd_refl _) p hp)]

theorem total (P : Primes) : ∑ n ∈ range (period P), w P n = period P * density P := by
  have hm := mean_factor P (fun p ↦ -(p.val:ℝ)⁻¹)
  have hI : Icc 1 (period P) = Ico 1 (period P+1) := by ext; simp
  change ∑ n ∈ Icc 1 (period P), w P n = _ at hm
  have hw : w P (period P) = w P 0 := by simpa only [add_zero] using periodic P 0
  rw [hI,sum_Ico_eq_sub _ (by omega),sum_range_succ,sum_range_one,hw,add_sub_cancel_right] at hm
  rw [hm,density]
  congr 1
  exact prod_congr rfl fun p _ ↦ by ring

def err (P : Primes) (m : ℕ) := ∑ d ∈ range m, w P d - (m:ℝ)*density P

theorem bounded (P : Primes) :
    ∃ C : ℝ, 1 ≤ C ∧ |density P| ≤ C ∧ ∀ m : ℕ, |err P m| ≤ C := by
  let c := ∑ m ∈ range (period P), |err P m|
  have hc : 0 ≤ c := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨1+|density P|+c,by linarith [abs_nonneg (density P)],by linarith,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < period P
    · have h : |err P m| ≤ c := single_le_sum (f := fun i ↦ |err P i|)
        (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hm)
      linarith [abs_nonneg (density P)]
    obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hm)
    have hn : n < m := by have := period_pos P; omega
    have ht : err P m = err P n := by
      rw [he,err,sum_range_add,total,err,Nat.cast_add]
      simp_rw [periodic]
      ring
    rw [ht]
    exact ih n hn

end LambertHeight.Sieve
