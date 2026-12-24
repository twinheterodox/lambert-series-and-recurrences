module

public import RareRepeats.LambertVariation.Supply

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve.Schedule
open Finset Real
open scoped Classical
variable (P : Schedule) {a i j : ℕ}

def smooth (a i j : ℕ) :=
  ∀ n ∈ (P.sample a).pool, ((n+P.s i j)/((a+P.s i j).gcd P.W)).Coprime P.W

def alarm (a i j n : ℕ) :=
  P.smooth a i j ∧ cap P.N j 1 <
    (((n+P.s i j)/((a+P.s i j).gcd P.W)).divisors.card:ℝ)

theorem alarm_loss (hi : i ∈ P.rows) (hj : j ∈ Icc 1 P.H)
    (hy : ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    (P.sample a).Loss (P.alarm a i j) (1/((j:ℝ)*(j+1)) / (16*P.N)) := by
  let g := (a+P.s i j).gcd P.W
  have hn := P.pos
  have h1 : 0 < j := (mem_Icc.mp hj).1
  by_cases hc : P.smooth a i j
  · have hb := P.budget_aux (g:=g) (le_refl 1) (a:=a) (i:=i) (j:=j) (by
      intro n h p hp hd
      have he := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd
      rwa [show ((n+P.s i j)/g).gcd P.W = 1 from hc n h] at he) hi hj rfl hy
    have hpos : 0 < cap P.N j 1 := by simp only [cap,Nat.divisors_one,card_singleton];positivity
    refine (Sample.loss_threshold (f:=fun n => (((n+P.s i j)/g).divisors.card:ℝ))
      (fun _ _ => Nat.cast_nonneg _) ?_ hpos).mono (fun _ _ h => h.2)
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (P.sample a).base_nn)
    simp only [cap,Nat.divisors_one,card_singleton,Nat.cast_one,one_pow,mul_one]
    rw [mul_pow,show 134=132+2 from rfl,pow_add _ 132 2,show 133=132+1 from rfl,pow_succ _ 132]
    field_simp
    linarith only [pow_le_pow_left₀ (by positivity) (show (j:ℝ) ≤ j+1 by linarith) 133]
  · exact (P.at_depth hi hj hy).mono (fun _ _ h => (hc h.1).elim)

def failed (a n : ℕ) := ∃ i ∈ P.rows, ∃ j ∈ Icc 1 P.H, P.alarm a i j n

theorem failure (a : ℕ)
    (hy : ∀ i ∈ P.rows, ∀ j ∈ Icc 1 P.H,
      ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    (P.sample a).Loss (P.failed a) (1/16) := by
  have hn := P.pos
  have row (i) (hi : i ∈ P.rows) :
      (P.sample a).Loss (fun n => ∃ j ∈ Icc 1 P.H, P.alarm a i j n) (1/(16*P.N)) := by
    refine (Sample.loss_any (fun j hj => P.alarm_loss hi hj (hy i hi j hj))).weaken ?_
    simp only [div_eq_mul_inv, ← sum_mul]
    simp only [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (inv_pairs _) (by positivity)
  refine (Sample.loss_list row).weaken ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (P.rows.card:ℝ) ≤ P.N by exact_mod_cast P.few]

end LambertVariation.Sieve.Schedule
