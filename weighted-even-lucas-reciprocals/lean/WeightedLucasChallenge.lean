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

open IntermediateField

theorem exclusion (b : ℝ) (hi : IsIntegral ℤ b) (hb : 1 < b)
    (hc : ∀ w : ℂ, IsConjRoot ℚ (b:ℂ) w → w ≠ (b:ℂ) → ‖w‖ ≤ 1) :
    beta b ∉ ℚ⟮b⟯ := by
  sorry

theorem all_strides (a : ℕ) (ha : 1 ≤ a) :
    weighted a ∉ ℚ⟮Real.sqrt 5⟯ := by
  sorry

end WeightedLucas
