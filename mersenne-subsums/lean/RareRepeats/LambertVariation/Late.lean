module

public import RareRepeats.LambertVariation.Parts

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence.Layout
open Finset Real
open scoped Classical

variable {a N K H Z t i j n : ℕ} {U : Layout a N K H Z} {V : Assignment U.tab Z t}

def balance (a : ℕ) := 8*Congruence.factor a
def tariff (a N t : ℕ) := 4*Congruence.factor a*(2^N)^2*((2^t)^N)^2

theorem center (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows)
    (hj : j ∈ Icc (K+2) H) :
    ((n+U.tab.s i j).gcd (U.W V)).divisors.card ≤ balance a*(j+1)^2 := by
  rw [middle hv hn hi hj]
  have h := (mem_Icc.mp hj).1
  refine (Sieve.count_mul _ _).trans ((Nat.mul_le_mul
    ((Nat.card_divisors_le_self _).trans (U.hub.late (j:=j) (by omega))) (U.tab.cost i hi)).trans ?_)
  unfold balance
  exact le_of_eq (by ring)

theorem cost_sq {I : Finset ℕ} {m : ℕ → ℕ} {D : ℕ} (y : ℕ)
    (h : ∀ i ∈ I, (m i).divisors.card ≤ D) (hd : 0 < D)
    (hp : 0 < ∏ i ∈ I, m i) (hi : I.card ≤ N) :
    (y.gcd ((∏ i ∈ I, m i)^2)).divisors.card ≤ (D^N)^2 := by
  refine (card_le_card (Nat.divisors_subset_of_dvd (pow_ne_zero 2 hp.ne')
    (Nat.gcd_dvd_right _ _))).trans ?_
  rw [sq,sq]
  have hc := (prod_cost h).trans (Nat.pow_le_pow_right hd hi)
  exact (Sieve.count_mul _ _).trans (Nat.mul_le_mul hc hc)

theorem price (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows)
    (hj : K+1 < j) :
    ((n+U.tab.s i j).gcd (U.W V)).divisors.card ≤ tariff a N t*(j+1)^(2+2*K) := by
  rw [expand hv hn hi j]
  have h1 := (Nat.card_divisors_le_self _).trans (U.hub.late (j:=j) hj.le)
  have h2 := (Nat.card_divisors_le_self _).trans (U.train.late (j:=j) (s:=U.tab.s i j)
    (by omega) (U.unit.of_dvd_right (dvd_mul_left _ _)) hn.early
    ((U.shift i hi j).of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2)))
  have h3 := cost_sq (n+U.tab.s i j) U.tab.cost (by decide) U.tab.positive U.few
  have h4 := cost_sq (n+U.tab.s i j) V.cost (by positivity) V.positive U.few
  refine (Sieve.count_mul _ _).trans ((Nat.mul_le_mul
    ((Sieve.count_mul _ _).trans (Nat.mul_le_mul
      ((Sieve.count_mul _ _).trans (Nat.mul_le_mul h1 h2)) h3)) h4).trans ?_)
  unfold tariff
  rw [pow_add]
  exact le_of_eq (by ring)

end LambertVariation.Congruence.Layout
