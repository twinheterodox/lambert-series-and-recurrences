module

public import Mathlib

@[expose] public section
namespace LargeBases
open Real Finset Filter
open scoped Classical

/-- The series converges for bounded multiplicities. Index zero contributes zero. -/
theorem convergence (b M : ℕ) (hb : 2 ≤ b) (f : ℕ → ℕ) (hf : ∀ d, f d ≤ M) :
    Summable (fun d : ℕ => (f d:ℝ) / ((b:ℝ)^d - 1)) := by
  sorry

/-- Theorem 1 with a bound uniform in the multiplicity. -/
theorem bounded_copies :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b M : ℕ, 2 ≤ b → 0 < M → B*M < b →
      ∀ f : ℕ → ℕ, (∀ d, f d ≤ M) → (Function.support f).Infinite →
        Irrational (∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) := by
  sorry

/-- The infinite single-copy selection in Theorem 1. -/
theorem single_copy :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B < b → ∀ A : Set ℕ, A.Infinite → 0 ∉ A →
      Irrational (∑' d : A, 1 / ((b:ℝ)^(d:ℕ) - 1)) := by
  sorry

/-- A fixed positive fraction of the base is allowed, after rounding down. -/
theorem linear_copies :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, 2 ≤ b → ∀ f : ℕ → ℕ,
      (∀ d, f d ≤ ⌊δ*b⌋₊) → (Function.support f).Infinite →
        Irrational (∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) := by
  sorry

/-- Theorem 2. Squarefreeness makes the h prime factors of w distinct. -/
theorem fixed_layer :
    ∃ r A : ℕ, ∃ C β : ℝ, 0 < r ∧ 0 < A ∧ 0 < C ∧ 0 < β ∧
      ∀ b : ℕ, 2 ≤ b → ∀ f : ℕ → ℕ, (∀ d, f d ≤ b) → (Function.support f).Infinite →
      (∃ q : ℚ, (q:ℝ) = ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) →
      ∃ c h : ℕ, 0 < c ∧ c ≤ A ∧ 0 < h ∧ c.primeFactorsList.length + h ≤ r ∧
      ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
        x * exp (-C * (log (log x))^2) ≤
          (((Icc 1 x).filter fun d => x < 2*d ∧ 0 < f d ∧ ∃ w : ℕ, d = c*w ∧
            Squarefree w ∧ w.primeFactorsList.length = h ∧
            ∀ p : ℕ, p.Prime → p ∣ w → (x:ℝ)^β < p).card:ℝ) := by
  sorry

/-- The same total prime count works for every positive epsilon. -/
theorem fixed_prime_count :
    ∃ r : ℕ, 0 < r ∧ ∀ b : ℕ, 2 ≤ b → ∀ f : ℕ → ℕ, (∀ d, f d ≤ b) →
      (Function.support f).Infinite →
      (∃ q : ℚ, (q:ℝ) = ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) →
      ∃ s : ℕ, 0 < s ∧ s ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
        (x:ℝ)^(1-ε) <
          (((Icc 1 x).filter fun d => x < 2*d ∧ 0 < f d ∧ d.primeFactorsList.length = s).card:ℝ) := by
  sorry

end LargeBases
