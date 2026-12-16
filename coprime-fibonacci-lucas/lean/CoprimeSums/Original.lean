module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace CoprimeSums
open Real IntermediateField Finset
open scoped goldenRatio Classical

abbrev K := ℚ⟮(√5 : ℝ)⟯

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

def kernel (z a b : ℝ) := (a*z+b*z^3)/(1-z^4)
def term (n : ℕ) (u v : ℝ) := u / n.fib + v / lucas n

def family (u v : ℕ → ℝ) : Prop :=
  (∀ n, u n ∈ K ∧ v n ∈ K) ∧ (Set.range fun n => (u n, v n)).Finite

def active (S : Set ℕ) (u v : ℕ → ℝ) := {n ∈ S | u n ≠ 0 ∨ v n ≠ 0}

def oddPart (S : Set ℕ) := {n ∈ S | Odd n}

def expanded (T : Set ℕ) (a b : ℕ → ℝ) (n : ℕ) :=
  if n ∈ T then kernel (φ⁻¹ ^ n) (a n) (b n) else 0

/-- The period-four input from Theorem 3 at the golden ratio, with only odd powers
in the numerator. It includes absolute convergence of the real series. -/
def periodicInput (T : Set ℕ) : Prop :=
  ∀ a b, family a b → Summable (expanded T a b) ∧
    ((∑' n, expanded T a b n) ∈ K ↔ (active T a b).Finite)

def weighted (S : Set ℕ) (u v : ℕ → ℝ) (n : ℕ) :=
  if n ∈ S then term n (u n) (v n) else 0

end CoprimeSums
