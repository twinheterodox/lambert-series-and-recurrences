module

public import RareRepeats.LambertVariation.Envelope

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real Filter Sieve
open scoped Classical Topology

namespace Sequence
variable {f : ℕ → ℤ} {b j y : ℕ} (A : Sequence b f)

include A in
theorem extra_divisor (hjpos : 0 < j) (h : contribution f j < contribution f y) :
    ∃ d ∈ y.divisors, ¬d ∣ j ∧ 0 < f d := by
  by_contra! h'
  have sumsub : ∑ d ∈ y.divisors, f d ≤ ∑ d ∈ y.divisors ∩ j.divisors, f d := by
    have hj := hjpos.ne'
    rw [show y.divisors ∩ j.divisors = y.divisors.filter (· ∈ j.divisors) by ext;simp]
    exact le_of_eq (sum_subset (filter_subset _ _) (fun d hd hh =>
      le_antisymm (h' d hd (fun he => hh (mem_filter.mpr ⟨hd,Nat.mem_divisors.mpr ⟨he,hj⟩⟩)))
        (A.nonneg d))).symm
  exact h.not_ge (sumsub.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    fun d _ _ => A.nonneg d))

def tailCost :=
  (A.L:ℝ) * A.C * (96 * exp 2000 * 3^143) * price 143

theorem extra (U : Trial) {n : ℕ}
    (hM : A.tailCost * (U.M:ℝ)^143 < (b:ℝ)^U.M)
    (hn : n ∈ U.draw.pool) (he : ¬U.sched.Excess 0 n) :
    ∃ j ∈ Icc 1 U.M, contribution f j < contribution f (U.m n+j) := by
  refine A.find_extra (U.m_pos n) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (A.majorize (by positivity) (U.at_tail hn he)) (Nat.cast_nonneg _)) ?_
  exact lt_of_eq_of_lt (by unfold tailCost;ring) hM

end Sequence

/-- A witness with repeated primes allowed, charged by its divisor count. -/
def Suitable (E : Finset ℕ) (l : ℝ) (v : ℕ) :=
  1 < v ∧ Disjoint v.primeFactors E ∧ ∀ p ∈ v.primeFactors, l < log p

namespace Sieve.Trial

variable {b : ℕ} {f : ℕ → ℤ} (U : Trial) (A : Sequence b f)

theorem discover (E : Finset ℕ) (hc : U.M*(E.card*(5*exp (-U.cutoff))) ≤ 1/8)
    (hM : A.tailCost * (U.M:ℝ)^143 < (b:ℝ)^U.M) :
    ∃ a ∈ Icc 1 U.M, ∃ v, Suitable E U.cutoff v ∧ log v ≤ 100000*U.t ∧
      (v.divisors.card:ℝ) ≤ envelope U.M ∧ 0 < f (a*v) := by
  obtain ⟨n,hn,he,ha⟩ := U.choose E hc
  obtain ⟨j,hj,hf⟩ := A.extra U hM hn he
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hd : j ∣ U.m n+j := dvd_add ((U.early hj).trans
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (U.wheel_dvd hn))) (dvd_refl _)
  have hq : j * U.cofactor n j = U.m n+j := Nat.mul_div_cancel' hd
  obtain ⟨d,hd',hx,hf'⟩ := A.extra_divisor hl hf
  obtain ⟨hd',hy⟩ := Nat.mem_divisors.mp hd'
  rw [← hq] at hd'
  obtain ⟨a,v,haj,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
  have hv' : v ∣ U.m n+j := hv.trans (Nat.div_dvd_of_dvd hd)
  have h1 : 1 < v := by
    have h2 := Nat.pos_of_dvd_of_pos hv' (Nat.pos_of_ne_zero hy)
    by_contra! h
    exact hx (by simpa [show v = 1 by omega] using haj)
  have h3 := Nat.primeFactors_mono hv (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos
    (Nat.div_dvd_of_dvd hd) (Nat.pos_of_ne_zero hy)))
  refine ⟨a,mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos haj hl,(Nat.le_of_dvd hl haj).trans hu⟩,
    v,⟨h1,Disjoint.mono_left h3 (ha j hj),?_⟩,?_,?_,hf'⟩
  · intro p hp
    exact U.cofactor_prime hn hj (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors (h3 hp))
  · have h4 := U.m_bound hn
    have h5 := U.j_le
    refine (log_le_iff_le_exp (by positivity)).mpr (le_trans ?_ (length_ub U.ht))
    exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) hv').trans (by omega :
      U.m n+j ≤ 4*length U.t)
  · have h4 := card_le_card (Nat.divisors_subset_of_dvd hy hv')
    exact le_trans (by exact_mod_cast h4) ((U.bound hn he hl).trans (envelope_inc hu))

end Sieve.Trial
end LambertVariation
