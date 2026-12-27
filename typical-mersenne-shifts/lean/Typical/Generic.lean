module
public import Typical.Holes

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

lemma requirements : ∃ S : ℕ → Set ℝ, (∀ n, holes (S n)) ∧
    ∀ t ∈ shifts, (∀ n, t ∉ S n) → avoids t := by
  obtain ⟨G,hG,h⟩ := atlas
  let : Countable G := hG.to_subtype
  obtain ⟨e,he⟩ := exists_surjective_nat (Option (G × Data))
  let T : Option (G × Data) → Set ℝ
    | none => ∅
    | some (g,d) => group g.val d
  refine ⟨fun n => T (e n),fun n => ?_,?_⟩
  · change holes (T (e n))
    cases e n with
    | none => exact empty_holes
    | some a => exact group_holes a.1 a.2
  intro t ht hn A hA ha
  obtain ⟨g,hg,hb⟩ := h t (value t A) ha
  obtain ⟨d,hd⟩ := grouped ht hA hb
  obtain ⟨n,en⟩ := he (some (⟨g,hg⟩,d))
  apply hn n
  change t ∈ T (e n)
  rw [en]
  exact hd

lemma holes_dense {S : Set ℝ} (hs : holes S) : Dense (closure S)ᶜ := by
  obtain ⟨k,hk,_,h⟩ := hs
  rw [Metric.dense_iff]
  intro x ε hε
  have hp : 0 < min (ε/2) 1 := by positivity
  obtain ⟨z,hz,hd⟩ := h x _ hp (min_le_right _ _)
  refine ⟨z,by rw [Metric.mem_ball,Real.dist_eq]; linarith [min_le_left (ε/2) 1],?_⟩
  intro hc
  obtain ⟨y,hy,hm⟩ := Metric.mem_closure_iff.mp hc (k * min (ε/2) 1 ^ 2) (by positivity)
  rw [dist_comm,Real.dist_eq] at hm
  exact (hd y hy).not_gt hm

/-- Theorem 1(ii). Intersect this dense Gδ with the open interval of shifts. -/
theorem topologically_generic : ∃ U : Set ℝ, IsGδ U ∧ Dense U ∧
    ∀ t ∈ U, t ∈ shifts → avoids t := by
  obtain ⟨S,hs,h⟩ := requirements
  refine ⟨⋂ n, (closure (S n))ᶜ,IsGδ.iInter (fun _ => isClosed_closure.isOpen_compl.isGδ),
    dense_iInter_of_isOpen (fun _ => isClosed_closure.isOpen_compl)
      (fun n => holes_dense (hs n)),?_⟩
  intro t ht hts
  exact h t hts fun n hm => Set.mem_iInter.mp ht n (subset_closure hm)

end Typical
