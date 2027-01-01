module
public import Mathlib

@[expose] public section
open Finset Filter
noncomputable section

namespace LargeBases
def value (f : ℕ → ℕ) (b : ℕ) : ℝ := ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d-1)
end LargeBases

namespace E257.Sieve
def classCount (S : Finset ℕ) (m a : ℕ) : ℝ :=
  ↑(S.filter (fun x => x ≡ a [MOD m])).card
end E257.Sieve

namespace Multiplicity.Primes
open E257.Sieve Real
def primes (X : ℕ) := (Ioo X (2*X)).filter Nat.Prime
def Maynard : Prop := ∃ γ : ℝ, 0 < γ ∧ ∀ B : ℕ, ∀ᶠ X : ℕ in atTop,
  ∃ e : ℕ, e.Prime ∧ B < e ∧ ∃ err : ℕ → ℝ, (∀ m, 0 ≤ err m) ∧
    (∀ m : ℕ, exp (log X/3) < (m:ℝ) → err m = 0) ∧
    (∀ m a : ℕ, 0 < m → m.Coprime e → (m:ℝ) ≤ exp (log X/3) → a.Coprime m →
      |classCount (primes X) m a - ((primes X).card:ℝ)/m.totient| ≤ err m) ∧
    ∑ m ∈ Icc 1 ⌊exp (log X/3)⌋₊, err m ≤ X * exp (-γ*√(log X))
end Multiplicity.Primes

namespace Multiplicity
open LargeBases
def w (b n : ℕ) : ℝ := 1 / ((b:ℝ)^n - 1)
def Represents (b : ℕ) (x : ℝ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ (∀ d, f d < b) ∧ (Function.support f).Infinite ∧ value f b = x

def Z (u : ℕ → ℤ) (n : ℕ) := ∑ d ∈ n.divisors, u d
open ArithmeticFunction in
def inverse (H : ℕ → ℤ) (n : ℕ) := ∑ d ∈ n.divisors, moebius (n/d) * H d
def V (m : ℕ) (u : ℕ → ℤ) := inverse (fun d => if m < d then Z u (d+1) else 0)
def Rule (m : ℕ) (u : ℕ → ℤ) : Prop :=
  (∀ i ≤ m, u i = 0) ∧ u (m+1) = 1 ∧
    ∀ n > m, 0 < Z u n ∧ u n = if 0 < V m u n then 1 else 0

def CoarseGrid (b m : ℕ) : Prop := ∀ a : ℕ, 1 ≤ a → a ≤ b^(m+1) →
  ∃! f, Represents b (a/(b:ℝ)^(2*m+1)) f
def FineGrid (b m : ℕ) : Prop := ∀ a : ℕ, 1 ≤ a → a ≤ b^(m+2) →
  ((∃! f, Represents b (a/(b:ℝ)^(2*m+2)) f) ↔
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k < b ∧ a = k*(b^(m+1)+1))
def Affordable (b M : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = 0 ∧ (∀ i, f i ≤ M) ∧ (Function.support f).Infinite ∧
    ¬ Irrational (value f b)
def Formula (b m N : ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ f, Represents b (1/(b:ℝ)^m) f → ∀ n > m, n ≤ m+N → (f n:ℤ) = b * u n - V m u n

open scoped Classical

/-- Convergence, strict dominance over the entire later tail, and uniqueness. -/
theorem dominance (b : ℕ) (hb : 2 ≤ b) :
    (∀ M : ℕ, ∀ f : ℕ → ℕ, (∀ i, f i ≤ M) →
      Summable (fun i : ℕ => (f i:ℝ) / ((b:ℝ)^i - 1))) ∧
    (∀ f : ℕ → ℕ, (∀ i, f i < b) → ∀ n > 0,
      (∑' j : ℕ, (f (n+(j+1)):ℝ) * w b (n+(j+1))) < w b n) ∧
    (∀ x f g, Represents b x f → Represents b x g → f = g) := by
  sorry

/-- The stated exceptional numerators are impossible even without a support condition. -/
theorem exclusions (b m k : ℕ) (hb : 4 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k) (hlt : k < b)
    (f : ℕ → ℕ) (hf : ∀ i, f i < b) :
    value f b ≠ (k:ℝ)*((b:ℝ)^(m+1)+1)/(b:ℝ)^(2*m+2) := by
  sorry

/-- Theorem 1. The two grids, with the exact number of absent numerators. -/
theorem grid_theorem (bv : Primes.Maynard) :
    ∀ᶠ b : ℕ in atTop, ∀ m ≥ 1, CoarseGrid b m ∧ FineGrid b m ∧
      ((Icc 1 (b^(m+2))).filter (fun a : ℕ =>
        ¬ ∃ f, Represents b (a/(b:ℝ)^(2*m+2)) f)).card = b-1 := by
  sorry

/-- The additive bound of Theorem 2 for the least feasible copy limit. -/
theorem minimum_copies (bv : Primes.Maynard) :
    ∃ C : ℕ, ∀ᶠ b : ℕ in atTop, Affordable b (b-1) ∧
      ∃ M, IsLeast {x | Affordable b x} M ∧ b-C ≤ M ∧ M ≤ b-1 := by
  sorry

/-- The unique common sign rule and affine digits on every fixed power window, uniformly in m. -/
theorem digit_rule (bv : Primes.Maynard) :
    (∀ m ≥ 1, ∃! u, Rule m u) ∧
    ∀ k : ℕ, ∀ᶠ b : ℕ in atTop, ∀ m ≥ 1,
      (∃! f, Represents b (1/(b:ℝ)^m) f) ∧
      ∀ u, Rule m u → Formula b m (b^k) u := by
  sorry

end Multiplicity
end
