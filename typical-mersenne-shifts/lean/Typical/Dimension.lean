module
public import Typical.Lower
public import Typical.Upper

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

lemma avoids_field {t : ℝ} (h : avoids t) : avoidsField t := by
  intro A hA hv
  exact h A hA (isAlgebraic_algebraMap (A := ℝ) (⟨value t A,hv⟩ : fieldAt t))

lemma avoids_rat {t : ℝ} (h : avoidsField t) : avoidsRat t := by
  intro A hA q he
  apply h A hA
  rw [he]
  simp

lemma fails {t : ℝ} (h : avoidsRat t) : ¬success t := by
  intro hs
  obtain ⟨m,A,hA,he,_⟩ := (hs 1 one_pos isAlgebraic_one).exists
  apply h A hA (1/2^m)
  simpa [u] using he

lemma sandwich {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hs : I ⊆ shifts)
    (P : ℝ → Prop) (hl : ∀ t, avoids t → P t) (hu : ∀ t, P t → ¬success t) :
    dimH {t ∈ I | P t} = (↑(1/2:ℝ≥0):ℝ≥0∞) := by
  apply le_antisymm
  · apply le_trans _ exceptional_bound
    exact dimH_mono fun t ht => ⟨hs ht.1,hu t ht.2⟩
  · exact (avoid_bound ho hi hs).trans (dimH_mono fun t ht => ⟨ht.1,hl t ht.2⟩)

/-- Theorem 1(iii) for every nonempty open subset of the shift interval. -/
theorem local_dimension (I : Set ℝ) (ho : IsOpen I) (hi : I.Nonempty) (hs : I ⊆ shifts) :
    dimH {t ∈ I | avoids t} = (↑(1/2:ℝ≥0):ℝ≥0∞) ∧
    dimH {t ∈ I | ¬success t} = (↑(1/2:ℝ≥0):ℝ≥0∞) ∧
    dimH {t ∈ I | avoidsRat t} = (↑(1/2:ℝ≥0):ℝ≥0∞) ∧
    dimH {t ∈ I | avoidsField t} = (↑(1/2:ℝ≥0):ℝ≥0∞) := by
  have hf : ∀ t, avoids t → ¬success t := fun _ h => fails (avoids_rat (avoids_field h))
  exact ⟨sandwich ho hi hs _ (fun _ => id) hf,sandwich ho hi hs _ hf (fun _ => id),
    sandwich ho hi hs _ (fun _ h => avoids_rat (avoids_field h)) (fun _ => fails),
    sandwich ho hi hs _ (fun _ => avoids_field) (fun _ h => fails (avoids_rat h))⟩

end Typical
