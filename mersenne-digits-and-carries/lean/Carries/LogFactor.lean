module
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Totient
public import Carries.IntegralCarry

@[expose] public section
noncomputable section
namespace Carries
open Filter Topology Finset
open scoped Classical

namespace Sieve

variable {n X D p : ℕ}

lemma log_decomp (hn : 0 < n) :
    Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ) * Real.log p := by
  have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [he,Real.log_prod (fun p hp => pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'))]
  simp only [Real.log_pow]

lemma log_of_dvd (hd : 0 < D) (hn : n ∣ D) :
    Real.log n = ∑ p ∈ D.primeFactors, (n.factorization p:ℝ) * Real.log p := by
  have hp := Nat.pos_of_dvd_of_pos hn hd
  rw [log_decomp hp]
  apply sum_subset (Nat.primeFactors_mono hn hd.ne')
  intro p h h'
  have hg : ¬ p ∣ n := fun hh => h' (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp h).1,hh,hp.ne'⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd hg]

lemma first_power (hp : p.Prime) (X : ℕ) :
    X / p ≤ X.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p X < Nat.log p X+2 by omega)]
  have he := single_le_sum (f := fun i => X / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p X+2) from mem_Ico.mpr (by omega))
  simpa using he

lemma coarse (hp : p.Prime) (h : p ≤ X) :
    (X:ℝ) * (1/p:ℝ) ≤ 2 * X.factorial.factorization p := by
  have hp' := hp.pos
  have h1 := Nat.div_pos h hp'
  have h2 := Nat.mul_le_mul_left p (first_power hp X)
  have h3 := Nat.le_mul_of_pos_right p h1
  have h4 := Nat.mod_add_div X p
  have h5 := Nat.mod_lt X hp'
  have h6 : X ≤ 2 * X.factorial.factorization p * p := by
    rw [mul_assoc,mul_comm (X.factorial.factorization p)]
    omega
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact_mod_cast h6

lemma prime_sum (hx : 0 < X) :
    (∑ p ∈ X.factorial.primeFactors, 1/(p:ℝ) * Real.log p) ≤ 2 * Real.log X := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by positivity)
  rw [mul_sum]
  calc
    _ ≤ 2 * Real.log X.factorial := by
      rw [log_decomp (Nat.factorial_pos X),mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (coarse hp' ((Nat.Prime.dvd_factorial hp').mp hd))
        (Real.log_nonneg (by exact_mod_cast hp'.pos))
    _ ≤ 2 * Real.log ((X:ℝ)^X) := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by have := Nat.factorial_pos X; positivity)
        (by exact_mod_cast Nat.factorial_le_pow X)) (by norm_num)
    _ = _ := by rw [Real.log_pow]; ring

end Sieve
end Carries
