module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Totient

@[expose] public section

/- Adapted for Lean 4.36.0 from uplift-universal-inc/qzeta_3-irrationality, revision d12d56f. -/

/-!
# Imports

Single import hub for the project.  Keeping every Mathlib import in one place makes the
dependency footprint auditable: `lake build QZeta3.Imports` builds exactly the Mathlib
closure the project needs (about 2 700 of Mathlib's 8 500 modules at `v4.34.1`).
-/
