module
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal
public import Carries.Fourth

@[expose] public section
noncomputable section
namespace Carries
open MeasureTheory Filter Topology Finset
open scoped Classical ENNReal

lemma cut_ergodic : Ergodic (fun u : Cut => u+1) μ := by
  let : SecondCountableTopology Ambient := inferInstanceAs (SecondCountableTopology (∀ n : ℕ, ZMod (n+1)))
  let : SecondCountableTopology Cut := TopologicalSpace.Subtype.secondCountableTopology (integers : Set Ambient)
  have hh : DenseRange (fun i : ℤ => i • (1:Cut)) := by simpa using dense_int
  simpa only [add_comm] using ergodic_add_left_of_denseRange_zsmul hh μ

lemma full_cut {A : Set Cut} (ha : MeasurableSet A) (hp : 0 < μ.real A)
    (hs : ∀ᵐ u ∂μ, u ∈ A → u+1 ∈ A) : ∀ᵐ u ∂μ, u ∈ A := by
  rcases cut_ergodic.ae_empty_or_univ_of_ae_le_preimage ha.nullMeasurableSet hs with h|h
  · have hz := measure_congr h
    rw [measure_empty] at hz
    exact (hp.ne' ((measureReal_eq_zero_iff).mpr hz)).elim
  exact h.mono fun u hu => hu.mpr (Set.mem_univ _)

lemma reflect_real (A : Set Cut) (ha : MeasurableSet A) :
    μ.real ((fun u : Cut => -(u+1)) ⁻¹' A) = μ.real A := by
  have h := (Measure.measurePreserving_neg μ).comp (measurePreserving_add_right μ (1:Cut))
  exact congrArg ENNReal.toReal (h.measure_preimage ha.nullMeasurableSet)

lemma union_prob {E : ℕ → Set Cut} (hm : Monotone E) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋃ n, E n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)

lemma inter_prob {E : ℕ → Set Cut} (hm : Antitone E) (he : ∀ n, MeasurableSet (E n)) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋂ n, E n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (he n).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩)

end Carries
