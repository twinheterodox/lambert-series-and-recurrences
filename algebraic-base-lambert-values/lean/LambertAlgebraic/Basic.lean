module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace LambertAlgebraic

def Z (b : ℂ) := ∑' n : ℕ, ((n:ℂ)+1)^2 / (b^(n+1)-1)

def golden : ℝ := (1 + Real.sqrt 5)/2

def goldenSum : ℝ := ∑' n : ℕ, ((n:ℝ)+1)^2 / (golden^(n+1)-1)

end LambertAlgebraic
