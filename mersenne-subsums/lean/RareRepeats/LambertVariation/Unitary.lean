module

public import RareRepeats.LambertVariation.Paint

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {E : Finset ℕ} {Q d : ℕ} {r : ℕ → ℕ}

theorem support (he : primes E) (hr : ∀ p ∈ E, 0 < r p) : (side E r).primeFactors = E := by
  induction E using Finset.induction_on with
  | empty => simp [side]
  | @insert p E hp ih =>
    have h := he.subset (subset_insert p E)
    have hq := he p (mem_insert_self _ _)
    rw [side_add hp,Nat.primeFactors_mul (pow_pos hq.pos _).ne' (h.pos _).ne',
      Nat.primeFactors_prime_pow (hr p (mem_insert_self _ _)).ne' hq,
      ih h (fun q hq => hr _ (mem_insert_of_mem hq)),singleton_union]

theorem factors (Q : ℕ) : primes Q.primeFactors := fun _ => Nat.prime_of_mem_primeFactors

theorem exponents (Q : ℕ) (p) (h : p ∈ Q.primeFactors) : 0 < Q.factorization p :=
  (factors Q p h).factorization_pos_of_dvd (Nat.mem_primeFactors.mp h).2.2
    (Nat.dvd_of_mem_primeFactors h)

theorem complement (hq : Q ≠ 0) (hs : E ⊆ Q.primeFactors) :
    side E Q.factorization ∈ Q.divisors ∧
      (side E Q.factorization).Coprime (Q / side E Q.factorization) := by
  let D := Q.primeFactors \ E
  have h : side D Q.factorization * side E Q.factorization = Q :=
    (prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hq).symm
  have hp := (factors Q).subset hs
  refine ⟨Nat.mem_divisors.mpr ⟨⟨side D Q.factorization,h.symm.trans (mul_comm _ _)⟩,hq⟩,?_⟩
  have hx : Q / side E Q.factorization = side D Q.factorization := by
    conv_lhs => lhs;rw [← h]
    exact Nat.mul_div_cancel _ (hp.pos _)
  rw [hx]
  exact side_pair hp ((factors Q).subset sdiff_subset) disjoint_sdiff_self_right

theorem unitary (hd : d ∈ Q.divisors) (hc : d.Coprime (Q/d)) :
    side d.primeFactors Q.factorization = d := by
  obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp hd
  have hp := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero h2)
  have hx := Nat.mul_div_cancel' h1
  have hu : Q/d ≠ 0 := by intro h;rw [h,mul_zero] at hx;exact h2 hx.symm
  have hf : Q.factorization = d.factorization + (Q/d).factorization :=
    (congrArg Nat.factorization hx.symm).trans (Nat.factorization_mul hp.ne' hu)
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hp.ne').symm
  refine prod_congr rfl ?_
  intro p h
  have h3 : ¬p ∣ Q/d := fun hl => Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,factors d p h,Nat.dvd_of_mem_primeFactors h,hl⟩ hc
  rw [hf,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd h3,add_zero]

theorem translate (hq : Q ≠ 0) (f : ℕ → ℤ) (n : ℕ) :
    corners f Q.primeFactors Q.factorization n =
      ∑ d ∈ Q.divisors.filter (fun d => d.Coprime (Q/d)), f (n*d) := by
  apply sum_bij' (fun E _ => side E Q.factorization) (fun d _ => d.primeFactors)
  · exact fun _ h => mem_filter.mpr (complement hq (mem_powerset.mp h))
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hq)
  · intro E he
    have h := mem_powerset.mp he
    exact support ((factors Q).subset h) (fun p hp => exponents Q p (h hp))
  · exact fun _ h => unitary (mem_filter.mp h).1 (mem_filter.mp h).2
  · exact fun _ _ => rfl

end LambertVariation.Cube
