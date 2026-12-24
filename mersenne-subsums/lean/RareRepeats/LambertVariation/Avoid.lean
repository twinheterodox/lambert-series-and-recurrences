module

public import RareRepeats.LambertVariation.Seed

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

theorem prime_penalty {p : ℕ} (hp : Nat.Prime p) : penalty p = 2 := by
  have he : p.primeFactors = {p} := by
    ext q
    rw [mem_singleton]
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors h) hp).mp
      (Nat.dvd_of_mem_primeFactors h),fun h => h.symm ▸ hp.mem_primeFactors_self⟩
  simp [penalty,he]

theorem Sample.escaped (D : Sample) {s g p : ℕ} {x : ℝ}
    (hg : (D.a+s).gcd D.W = g) (hx : x ≤ D.t)
    (h : ∀ n ∈ D.pool, p ∈ ((n+s)/g).primeFactors → x < log p) :
    D.Loss (fun n => p ∈ ((n+s)/g).primeFactors) (5*exp (-x)) := by
  by_cases he : ∃ n ∈ D.pool, p ∈ ((n+s)/g).primeFactors
  · obtain ⟨n,hn,hp⟩ := he
    have h1 := Nat.prime_of_mem_primeFactors hp
    have h2 := exp_lt_exp.mpr (h n hn hp)
    rw [exp_log (by exact_mod_cast h1.pos)] at h2
    have h3 : D.Loss (fun n => p ∣ (n+s)/g) (2*penalty p/p + exp (-59000*D.t)) :=
      D.incidence hg h1.pos
    refine (h3.mono (fun _ _ => Nat.dvd_of_mem_primeFactors)).weaken ?_
    rw [prime_penalty h1]
    have ht := D.ht
    have h4 := exp_le_exp.mpr (by linarith : -59000*D.t ≤ -x)
    have h5 : 2*2/(p:ℝ) ≤ 4*exp (-x) := by
      rw [exp_neg,← div_eq_mul_inv]
      norm_num
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h2.le
    linarith
  · have hh : ∑ n ∈ D.pool, mark (p ∈ ((n+s)/g).primeFactors) = 0 :=
      sum_eq_zero fun n hn => mark_no (fun h' => he ⟨n,hn,h'⟩)
    exact hh.le.trans (mul_nonneg D.base_nn (by positivity))

namespace Trial
variable (U : Trial)

def cutoff := U.t/(U.M:ℝ)^2

theorem chance (E : Finset ℕ) :
    U.draw.Loss (fun n => ∃ j ∈ Icc 1 U.M, ∃ p ∈ E, p ∈ (U.cofactor n j).primeFactors)
      (U.M*(E.card*(5*exp (-U.cutoff)))) := by
  have hm := U.hm
  have ht := U.ht
  have h0 : U.cutoff ≤ U.draw.t := div_le_self (by change 0 ≤ U.t;linarith)
    (one_le_pow₀ (by exact_mod_cast hm))
  have each (j) (hj : j ∈ Icc 1 U.M) (p : ℕ) (_ : p ∈ E) :
      U.draw.Loss (fun n => p ∈ (U.cofactor n j).primeFactors) (5*exp (-U.cutoff)) := by
    have he (n : ℕ) : U.cofactor n j = (n+U.sched.s 0 j)/j := by
      change (n+wheels U.M+j)/j = (n+(wheels U.M+j))/j
      rw [add_assoc]
    simp only [he]
    refine U.draw.escaped (U.gcd_eq hj) h0 ?_
    intro n hn hp
    rw [← he] at hp
    exact U.cofactor_prime hn hj (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Sample.loss_list (fun j hj =>
    Sample.loss_list (each j hj))

theorem choose (E : Finset ℕ) (hc : U.M*(E.card*(5*exp (-U.cutoff))) ≤ 1/8) :
    ∃ n ∈ U.draw.pool, ¬U.sched.Excess 0 n ∧
      ∀ j ∈ Icc 1 U.M, Disjoint (U.cofactor n j).primeFactors E := by
  have hy := U.sched.excess 0 (by
    intro i _ j hj n hn
    have h1 : j ≤ length U.t := (mem_Icc.mp hj).2
    have h2 := U.m_bound hn
    refine le_trans ?_ (length_ub U.ht)
    change ((n+(wheels U.M+j):ℕ):ℝ) ≤ _
    rw [← add_assoc]
    exact_mod_cast (by omega : U.m n+j ≤ 4*length U.t))
  obtain ⟨n,hn,he⟩ := (hy.union ((U.chance E).weaken hc)).avoid (by norm_num)
  exact ⟨n,hn,fun h => he (.inl h),fun j hj => disjoint_left.mpr (fun p hp h =>
    he (.inr ⟨j,hj,p,h,hp⟩))⟩

end Trial
end LambertVariation.Sieve
