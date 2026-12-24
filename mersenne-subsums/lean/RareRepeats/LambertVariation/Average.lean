module

public import RareRepeats.LambertVariation.Allowed

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve.Sample
open Finset Real
open scoped Classical

variable (D : Sample) {s g k : ℕ} {S : Finset ℕ}

theorem base_nn : 0 ≤ D.base := (exp_pos _).le.trans D.base_lb

theorem truncation (hg : (D.a+s).gcd D.W = g)
    (hs : ∀ p ∈ S, Nat.Prime p)
    (hy : ∀ n ∈ D.pool, ((n+s:ℕ):ℝ) ≤ exp (100000*D.t))
    (ha : ∀ n ∈ D.pool, ((n+s)/g).primeFactors ⊆ S) :
    ∑ n ∈ D.pool, (↑((n+s)/g).divisors.card:ℝ) ≤
      D.base * (6*exp (4*harmonic S)) := by
  let M := ⌊exp (50000*D.t)⌋₊
  let J := short M S
  have hj : Closed J := closed_short _ _
  have bound (n) (hn : n ∈ D.pool) : little ((n+s)/g) ⊆ J := by
    intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    have h3 := (Nat.mem_divisors.mp h1)
    have h4 : (d:ℝ)*d ≤ exp (100000*D.t) :=
      (show (d:ℝ)*d ≤ ↑(n+s:ℕ) by exact_mod_cast h2.trans (Nat.div_le_self _ _)).trans (hy n hn)
    rw [show (100000:ℝ)*D.t=50000*D.t+50000*D.t by ring,exp_add] at h4
    have h5 : (d:ℝ) ≤ exp (50000*D.t) := by nlinarith [exp_pos (50000*D.t)]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h1,Nat.le_floor h5⟩,
      (Nat.primeFactors_mono h3.1 h3.2).trans (ha n hn)⟩
  have hi (n) (hn : n ∈ D.pool) : (↑((n+s)/g).divisors.card:ℝ) ≤
      2*(∑ d ∈ J, mark (d ∣ (n+s)/g)) := by
    rw [count_mark]
    have he : little ((n+s)/g) ⊆ J.filter (· ∣ (n+s)/g) := fun d hd =>
      mem_filter.mpr ⟨bound n hn hd,(Nat.mem_divisors.mp (mem_filter.mp hd).1).1⟩
    exact_mod_cast (little_size _).trans (Nat.mul_le_mul_left 2 (card_le_card he))
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum,sum_comm]
  have hh := sum_le_sum (s:=J) (fun d hd => D.incidence hg (hj.pos d hd))
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [← mul_sum,sum_add_distrib,mul_div_assoc,sum_const,nsmul_eq_mul]
  have hc : (J.card:ℝ) ≤ exp (50000*D.t) := by
    have ht : J.card ≤ M := (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    exact (show (J.card:ℝ) ≤ M by exact_mod_cast ht).trans (Nat.floor_le (exp_pos _).le)
  have he : (J.card:ℝ)*exp (-59000*D.t) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_one_iff]; linarith [D.ht]
  have hf := hj.penalty_sum hs (fun d hd => (mem_filter.mp hd).2)
  have h₁ : 1 ≤ exp (4*harmonic S) :=
    one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by positivity))
  rw [← mul_assoc,mul_comm 2 D.base,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) D.base_nn

theorem exceptional_factor {p n : ℕ} (hg : (D.a+s).gcd D.W = g) (hn : n ∈ D.pool)
    (hp : p ∈ ((n+s)/g).primeFactors) (hd : p ∣ D.W) : p ∣ g := by
  have he := (D.gcd_at hn s).trans hg
  have hw : g ∣ n+s := he ▸ Nat.gcd_dvd_left _ _
  have h1 := (Nat.mem_primeFactors.mp hp).2.1
  exact (Nat.dvd_gcd (h1.trans (Nat.div_dvd_of_dvd hw)) hd).trans he.dvd

end LambertVariation.Sieve.Sample
