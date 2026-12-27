module
public import Typical.Graphs

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open TopologicalSpace

lemma enumerate {X ι : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (S : Set X) (f : ι → X → Prop)
    (h : ∀ z ∈ S, ∃ i, ∀ᶠ v in 𝓝 z, v ∈ S → f i v) :
    ∃ T : Set ι, T.Countable ∧ ∀ v ∈ S, ∃ i ∈ T, f i v := by
  let U (i : ι) := interior {v | v ∈ S → f i v}
  have hs : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i,hi⟩ := h z hz
    exact Set.mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr hi⟩
  obtain ⟨T,hT,ht⟩ := (IsLindelof.of_coe (s:=S)).elim_countable_subcover U
    (fun _ => isOpen_interior) hs
  refine ⟨T,hT,fun v hv => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht hv)
  obtain ⟨a,b⟩ := Set.mem_iUnion.mp hi
  exact ⟨i,a,interior_subset b hv⟩

theorem atlas : ∃ G : Set (ℝ → ℝ), G.Countable ∧
    ∀ t x : ℝ, IsAlgebraic (fieldAt t) x → ∃ g ∈ G, branch g (t,x) := by
  choose T hc ht using fun P : Eqn => enumerate {v | regularPoint P v} branch
    (fun _ hv => graph_point hv)
  refine ⟨⋃ P, T P,Set.countable_iUnion hc,?_⟩
  intro t x h
  obtain ⟨P,he,hp⟩ := simple_relation h
  obtain ⟨g,hg,hb⟩ := ht P (t,x) ⟨he,hp⟩
  exact ⟨g,Set.mem_iUnion.mpr ⟨P,hg⟩,hb⟩

end Typical
