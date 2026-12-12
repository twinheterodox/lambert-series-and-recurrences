module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
namespace LambertAlgebraic

def Z (b : ℂ) := ∑' n : ℕ, ((n:ℂ)+1)^2 / (b^(n+1)-1)

end LambertAlgebraic

namespace LambertHeight
open Real Finset IntermediateField LambertAlgebraic Polynomial

def conjugates (f : ℤ[X]) := (f.map (algebraMap ℤ ℂ)).roots.toFinset
def measure (f : ℤ[X]) := ‖(f.leadingCoeff:ℂ)‖ * ∏ w ∈ conjugates f, max 1 ‖w‖
def places (z : ℂ) : ℕ := if z.im = 0 then 1 else 2
def radical : ℝ := 3 + sqrt 3
def radicalSum : ℝ := ∑' n : ℕ, ((n:ℝ)+1)^2 / (radical^(n+1)-1)
def larger (m : ℕ) : ℝ := (m + sqrt ((m:ℝ)^2-8))/4

theorem exclusion (z : ℂ) (f : ℤ[X]) (hf : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hz : aeval z f = 0) (hb : 1 < ‖z‖)
    (hm : log (measure f) / (places z * log ‖z‖) < 352*π^2/2889) :
    Z z ∉ ℚ⟮z⟯ := by
  sorry

theorem radical_exclusion : radicalSum ∉ ℚ⟮Real.sqrt 3⟯ := by
  sorry

theorem family_exclusion (m : ℕ) (hm : 129 ≤ m) :
    Z (larger m) ∉ ℚ⟮(larger m:ℂ)⟯ := by
  sorry

end LambertHeight
