module

public import CoprimeSums.Shared
public import CoprimeSums.Irrational
public import CoprimeSums.Wheel

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

theorem rational_changes {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (p t : ℕ → Bool)
    (hf : {n ∈ S | p n ≠ t n}.Finite) :
    ((∑' n, selected S p n) - (∑' n, selected S t n)) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  let a (b : Bool) (n : ℕ) : ℚ := if b then (n.fib:ℚ)⁻¹ else (lucas n:ℚ)⁻¹
  refine ⟨∑ n ∈ hf.toFinset, (a (p n) n - a (t n) n),?_⟩
  rw [←(choice_sum hs p).tsum_sub (choice_sum hs t),tsum_eq_sum (s := hf.toFinset),
    Rat.cast_sum]
  · refine sum_congr rfl fun n hn => ?_
    have hm := (hf.mem_toFinset.mp hn).1
    cases h1 : p n <;> cases h2 : t n <;> simp [a,selected,hm,h1,h2]
  intro n hn
  by_cases hm : n ∈ S
  · have hh : p n = t n := by
      by_contra he
      exact hn (hf.mem_toFinset.mpr ⟨hm,he⟩)
    simp [selected,hh]
  · simp [selected,hm]

theorem prime_independence (r u v : ℝ) (hr : r ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (eq : r + u*(∑' n : ℕ, if n.Prime then (1:ℝ)/n.fib else 0) +
      v*(∑' n : ℕ, if n.Prime then (1:ℝ)/lucas n else 0) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  have hp : {n : ℕ | n.Prime}.Pairwise Nat.Coprime :=
    fun _ hm _ hn hh => (Nat.coprime_primes hm hn).mpr hh
  refine independence hp Nat.infinite_setOfPred_prime r u v hr hu hv ?_
  simpa using eq

variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

theorem generating_summable (h : Base σ α) (ho : ∀ n ∈ S, Odd n)
    {j : ℕ} (hj : j ∈ Icc 1 4) : Summable (generating S (σ α) j) :=
  (four_series h ho hj).1

theorem powers_summable (h : Base σ α) (hp : ∀ n ∈ S, 0 < n) {d : ℕ} (hd : 0 < d) :
    Summable (fun n : ℕ => if n ∈ S then ((σ α ^ d)^n-1)⁻¹ else 0) :=
  (power_series h hp hd).1
end CoprimeSums
