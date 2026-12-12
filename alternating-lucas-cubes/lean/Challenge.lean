module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section
namespace AlternatingLucas

/-- Lucas sequence of the first kind with trace P and norm Q. -/
def U (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => P * U P Q (n+1) - Q * U P Q n

/-- Theorem 1.1, indexed from n = 0 to give the first term a positive sign. -/
theorem alternating_cubes (P Q : ℤ) (h : Q = -1 ∧ 1 ≤ P ∨ Q = 1 ∧ 3 ≤ P) :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (U P Q (n+1) : ℝ)^3) := by
  sorry

/-- Corollary 1.2, all positive strides. -/
theorem alternating_strides (P Q : ℤ) (h : Q = -1 ∧ 1 ≤ P ∨ Q = 1 ∧ 3 ≤ P)
    (k : ℕ) (hk : 1 ≤ k) :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (U P Q (k*(n+1)) : ℝ)^3) := by
  sorry

/-- The Fibonacci specialization in the title. -/
theorem fibonacci_cubes :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (Nat.fib (n+1) : ℝ)^3) := by
  sorry

end AlternatingLucas
