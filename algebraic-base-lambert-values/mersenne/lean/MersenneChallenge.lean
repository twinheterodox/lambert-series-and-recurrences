module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section
noncomputable section
namespace Mersenne

def M (z : ℂ) (j : ℕ) := ∑' n : ℕ, ((z^(n+1)-1)^j)⁻¹
def MReal (b : ℝ) (j : ℕ) := ∑' n : ℕ, ((b^(n+1)-1)^j)⁻¹

def values (z : ℂ) : Fin 4 → ℂ := ![1,M z 1,M z 2,M z 3]
def realValues (b : ℝ) : Fin 4 → ℝ := ![1,MReal b 1,MReal b 2,MReal b 3]

open IntermediateField
open scoped ComplexConjugate

theorem independent (b : ℕ) (hb : 2 ≤ b) :
    LinearIndependent ℚ (realValues b) := by
  sorry

theorem irrational_cubes : Irrational (MReal 2 3) := by
  sorry

theorem field_independent (z : ℂ) (hi : IsIntegral ℤ z) (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → w ≠ conj z → ‖w‖ ≤ 1) :
    LinearIndependent ℚ⟮z⟯ (values z) := by
  sorry

end Mersenne
