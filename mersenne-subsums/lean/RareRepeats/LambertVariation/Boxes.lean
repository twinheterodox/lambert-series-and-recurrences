module

public import RareRepeats.LambertVariation.Scarcity
public import Mathlib.Data.Finset.NatDivisors

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
variable {E F : Finset ℕ} {r u : ℕ → ℕ} {p m n x y j : ℕ} {f : ℕ → ℤ}

theorem side_pair (he : primes E) (hf : primes F) (hd : Disjoint E F) :
    (side E r).Coprime (side F u) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  exact (((Nat.coprime_primes (he p hp) (hf q hq)).mpr
    (fun e => disjoint_left.mp hd hp (e.symm ▸ hq)) ).pow_left _).pow_right _

theorem prime_side (he : primes E) (hp : Nat.Prime p) (h : p ∉ E) :
    (p^m).Coprime (side E u) := by
  exact Nat.coprime_prod_right_iff.mpr fun q hq =>
    (((Nat.coprime_primes hp (he q hq)).mpr (fun e => h (e.symm ▸ hq))).pow_left _).pow_right _

theorem side_far (he : primes E) (h : ∀ p ∈ E, n < p) (u : ℕ → ℕ) : Far n (side E u) := by
  intro p hp hd
  by_contra h'
  have hh : p ∉ E := fun h'' => h' (h p h'')
  have hc := prime_side (m:=1) (u:=u) he hp hh
  rw [pow_one] at hc
  exact hp.coprime_iff_not_dvd.mp hc hd

theorem divisor_sum (hc : x.Coprime y) (g : ℕ → ℤ) :
    ∑ d ∈ (x*y).divisors, g d = ∑ u ∈ x.divisors, ∑ v ∈ y.divisors, g (u*v) := by
  rw [Nat.divisors_mul,Finset.mul_def,sum_image hc.mul_injOn_divisors,sum_product]

theorem locate {ι : Type} {D : ℤ} {T : Finset ι} {g : ι → ℤ}
    (h : ¬D ∣ ∑ i ∈ T, g i) : ∃ i ∈ T, ¬D ∣ g i := by
  by_contra! hn
  exact h (dvd_sum hn)

def block (E : Finset ℕ) (m : ℕ) := side E (fun _ => 2*m-1)

theorem slice (hm : 0 < m) (he : primes E)
    (h : ¬(2:ℤ)^j ∣ ∑ d ∈ (block E m).divisors, f (x*d)) :
    ∃ n, x ∣ n ∧ n ∣ x*block E m ∧ ¬(2:ℤ)^j ∣ corners f E (fun _ => m) n := by
  induction E using Finset.induction_on generalizing f x with
  | empty => exact ⟨x,dvd_refl _,dvd_mul_right _ _,by simpa [block,side,corners] using h⟩
  | @insert p E hp ih =>
    have he' := he.subset (subset_insert p E)
    have hq := he p (mem_insert_self _ _)
    have heq : block (insert p E) m = p^(2*m-1)*block E m := side_add hp _
    have hc : (p^(2*m-1)).Coprime (block E m) := prime_side he' hq hp
    rw [heq,divisor_sum hc,Nat.sum_divisors_prime_pow hq,show 2*m-1+1=m+m by omega,
      sum_range_add,← sum_add_distrib] at h
    obtain ⟨i,hi,hb⟩ := locate h
    rw [← sum_add_distrib] at hb
    let g (v : ℕ) := f v + f (v*p^m)
    have hb' : ¬(2:ℤ)^j ∣ ∑ d ∈ (block E m).divisors, g (x*p^i*d) := by
      convert hb using 2
      refine sum_congr rfl fun d _ => ?_
      unfold g
      rw [pow_add]
      congr 2 <;> ring
    obtain ⟨n,hn,hn',ho⟩ := ih he' hb'
    refine ⟨n,(dvd_mul_right _ _).trans hn,hn'.trans ?_,?_⟩
    · rw [heq,← mul_assoc]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by
        have := mem_range.mp hi
        omega))) (dvd_refl _)
    rw [fold hp]
    exact ho

end LambertVariation.Cube
