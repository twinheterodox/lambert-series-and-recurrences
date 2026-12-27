module
public import Mathlib

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology MeasureTheory

/-- Bit n selects the paper's term with index n + 1. -/
abbrev Bits := ℕ → Bool

def w (t : ℝ) (n : ℕ) := 1 / (2 ^ (n+1) - t)

def value (t : ℝ) (A : Bits) := ∑' n, if A n then w t n else 0

def endless (A : Bits) := ∀ k : ℕ, ∃ i ≥ k, A i = true

def u (m : ℕ) : ℝ := 1 / 2^m

def uniqueInfinite (t y : ℝ) :=
  ∃ A, endless A ∧ value t A = y ∧ ∀ B, value t B = y → B = A

def fieldAt (t : ℝ) := IntermediateField.adjoin ℚ ({t} : Set ℝ)

def success (t : ℝ) := ∀ x : ℝ, 0 < x → IsAlgebraic (fieldAt t) x →
  ∀ᶠ m in atTop, uniqueInfinite t (x * u m)

def avoids (t : ℝ) := ∀ A, endless A → Transcendental (fieldAt t) (value t A)

def avoidsField (t : ℝ) := ∀ A, endless A → value t A ∉ fieldAt t

def avoidsRat (t : ℝ) := ∀ A, endless A → ∀ q : ℚ, value t A ≠ q

def shifts := Set.Ioo (0:ℝ) 2

def miss (m : ℕ) := {t ∈ shifts | ¬ ∃ A, endless A ∧ value t A = u m}

def prob (s : Set ℝ) : ℝ := volume.real (s ∩ shifts) / 2

open MeasureTheory.Measure
open scoped NNReal ENNReal

theorem almost_every : ∀ᵐ t ∂volume, t ∈ shifts → success t := by sorry

theorem topologically_generic : ∃ U : Set ℝ, IsGδ U ∧ Dense U ∧
    ∀ t ∈ U, t ∈ shifts → avoids t := by sorry

theorem local_dimension (I : Set ℝ) (ho : IsOpen I) (hi : I.Nonempty) (hs : I ⊆ shifts) :
    dimH {t ∈ I | avoids t} = (↑(1/2:ℝ≥0):ℝ≥0∞) ∧
    dimH {t ∈ I | ¬success t} = (↑(1/2:ℝ≥0):ℝ≥0∞) ∧
    dimH {t ∈ I | avoidsRat t} = (↑(1/2:ℝ≥0):ℝ≥0∞) ∧
    dimH {t ∈ I | avoidsField t} = (↑(1/2:ℝ≥0):ℝ≥0∞) := by sorry

theorem one_failure :
    Tendsto (fun m : ℕ => (4:ℝ)^m * prob (miss m)) atTop (𝓝 (18/35)) := by sorry

theorem later_failure :
    Tendsto (fun m : ℕ => (4:ℝ)^m * prob (⋃ j : ℕ, miss (m+j))) atTop (𝓝 (24/35)) := by sorry

end Typical
