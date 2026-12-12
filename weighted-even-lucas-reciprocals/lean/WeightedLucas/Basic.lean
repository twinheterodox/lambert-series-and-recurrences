module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot

@[expose] public section
noncomputable section
namespace WeightedLucas

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

def beta (b : ℝ) := ∑' n : ℕ, ((n:ℝ)+1) / (b^(n+1)+(b^(n+1))⁻¹)

def weighted (a : ℕ) := ∑' n : ℕ, ((n:ℝ)+1) / (lucas (2*a*(n+1)):ℝ)

end WeightedLucas
