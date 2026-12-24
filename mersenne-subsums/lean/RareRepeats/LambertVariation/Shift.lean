module

public import RareRepeats.LambertVariation.Budget

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve.Schedule
open Finset Real
open scoped Classical

variable (P : Schedule) {i j a g : ℕ}

theorem budget_aux {r : ℕ} (hgp : 1 ≤ r)
    (he : ∀ n ∈ (P.sample a).pool, ∀ p ∈ ((n+P.s i j)/g).primeFactors, p ∣ P.W → p ∣ r)
    (hi : i ∈ P.rows) (hj : j ∈ Icc 1 P.H)
    (hg : (a+P.s i j).gcd P.W = g)
    (hy : ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    ∑ n ∈ (P.sample a).pool, (↑((n+P.s i j)/g).divisors.card:ℝ) ≤
      (P.sample a).base * (6 * exp 2000 * ((P.N:ℝ)*j)^132 * (r.divisors.card:ℝ)^8) := by
  let D := P.sample a
  let k := P.N*j
  let S := D.pool.biUnion fun n => ((n+P.s i j)/g).primeFactors
  have hk : 1 ≤ k := Nat.mul_pos P.pos (mem_Icc.mp hj).1
  have h : ∀ p ∈ S, Nat.Prime p ∧ log p ≤ 100000*P.t ∧
      (p ≤ 2*k ∨ p ∣ r ∨ P.t/(k:ℝ)^2 < log p) := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hp
    have hp' : p ∣ n+P.s i j := h2.trans (Nat.div_dvd_of_dvd
      (((D.gcd_at hn _).trans hg) ▸ Nat.gcd_dvd_left _ _))
    have h4 := (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2).trans (Nat.div_le_self _ _)
    refine ⟨h1,(log_le_iff_le_exp (by exact_mod_cast h1.pos)).mpr
      ((show (p:ℝ) ≤ ((n+P.s i j:ℕ):ℝ) by exact_mod_cast h4).trans (hy n hn)),?_⟩
    by_cases hw : p ∣ P.W
    · exact .inr (.inl (he n hn p hp hw))
    rcases P.restriction hn hi hj h1 hp' hw with h5|h5
    · exact .inl h5
    · exact .inr (.inr (by simpa [k] using h5))
  refine (D.truncation hg (fun p hp => (h p hp).1) hy
    (fun n hn _ hp => mem_biUnion.mpr ⟨n,hn,hp⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ D.base_nn
  have hh := mul_le_mul_of_nonneg_left (exponential_cost P.ht hk hgp h) (by norm_num : (0:ℝ)≤6)
  simpa only [k,Nat.cast_mul,mul_assoc] using hh

theorem budget (hi : i ∈ P.rows) (hj : j ∈ Icc 1 P.H)
    (hg : (a+P.s i j).gcd P.W = g)
    (hy : ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    ∑ n ∈ (P.sample a).pool, (↑((n+P.s i j)/g).divisors.card:ℝ) ≤
      (P.sample a).base * (6 * exp 2000 * ((P.N:ℝ)*j)^132 * (g.divisors.card:ℝ)^8) := by
  exact P.budget_aux (hg ▸ Nat.gcd_pos_of_pos_right _ P.hw)
    (fun _ hn _ hp hw => (P.sample a).exceptional_factor hg hn hp hw) hi hj hg hy

theorem shifted (hi : i ∈ P.rows) (hj : j ∈ Icc 1 P.H)
    (hg : (a+P.s i j).gcd P.W = g)
    (hy : ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    ∑ n ∈ (P.sample a).pool, (↑(n+P.s i j).divisors.card:ℝ) ≤
      (P.sample a).base * (6 * exp 2000 * ((P.N:ℝ)*j)^132 * (g.divisors.card:ℝ)^9) := by
  let D := P.sample a
  have hh := mul_le_mul_of_nonneg_right (P.budget hi hj hg hy)
    (Nat.cast_nonneg (α:=ℝ) g.divisors.card)
  rw [sum_mul] at hh
  refine le_trans (sum_le_sum ?_) (hh.trans (by rw [show 9 = 8+1 by rfl,pow_succ _ 8];exact le_of_eq (by ring)))
  intro n hn
  have h : g ∣ n+P.s i j := ((D.gcd_at hn _).trans hg) ▸ Nat.gcd_dvd_left _ _
  have he := count_mul ((n+P.s i j)/g) g
  rw [Nat.div_mul_cancel h] at he
  exact_mod_cast he

end LambertVariation.Sieve.Schedule
