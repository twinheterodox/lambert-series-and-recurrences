module
public import Carries.ValuationSets

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal

variable {T : Cut → ℤ} {ε : ℝ}

lemma compact_loss {A : Set Cut} (ha : MeasurableSet A) (hε : 0 < ε) :
    ∃ K ⊆ A, IsCompact K ∧ μ.real (A \ K) < ε := by
  obtain ⟨K,hk,hc,he⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr hε).ne'
  exact ⟨K,hk,hc,(ENNReal.toReal_lt_of_lt_ofReal he)⟩

lemma OfValuations.level (hv : OfValuations T) (ht : Measurable T)
    (z : ℤ) (hε : 0 < ε) :
    ∃ (D : ℕ) (A : Set Cut), 0 < D ∧ Val D (· ∈ A) ∧
      μ.real {u | (u ∈ A) ≠ (T u = z)} < ε := by
  obtain ⟨E,he,h0,hh⟩ := hv
  let F := {u | T u = z}
  have hf : MeasurableSet F := ht (measurableSet_singleton z)
  obtain ⟨K,hk,hc,h1⟩ := compact_loss (he.inter hf) (show 0 < ε/2 by positivity)
  obtain ⟨L,hl,hd,h2⟩ := compact_loss (he.inter hf.compl) (show 0 < ε/2 by positivity)
  obtain ⟨D,A,hp,ha,hb,hu⟩ := distinguish hc hd fun u h v k hx =>
    (hl k).2 ((hh u (hk h).1 v (hl k).1 hx).symm.trans (hk h).2)
  refine ⟨D,A,hp,hu,?_⟩
  have hs : {u | (u ∈ A) ≠ (T u = z)} ⊆ ((E ∩ F) \ K) ∪ ((E ∩ Fᶜ) \ L) ∪ Eᶜ := by
    intro u hu
    by_cases h : u ∈ E
    · left
      by_cases hf : T u = z
      · exact Or.inl ⟨⟨h,hf⟩,fun k => hu (propext (iff_of_true (ha k) hf))⟩
      exact Or.inr ⟨⟨h,hf⟩,fun k => hu (propext (iff_of_false
        (fun hv => Set.disjoint_left.mp hb hv k) hf))⟩
    exact Or.inr h
  have hx : μ.real Eᶜ = 0 := (measureReal_eq_zero_iff).mpr h0
  apply lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith [measureReal_union_le (μ := μ) ((E ∩ F) \ K) ((E ∩ Fᶜ) \ L)]

lemma OfValuations.finite (hv : OfValuations T) (ht : Measurable T)
    (s : Finset ℤ) (hε : 0 < ε) :
    ∃ (D : ℕ) (t : Cut → ℤ), 0 < D ∧ Val D t ∧
      μ.real {u | T u ∈ s ∧ t u ≠ T u} < ε := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    exact ⟨1,fun _ => 0,by decide,fun _ _ _ => rfl,by simpa using hε⟩
  | @insert z s _ ih =>
    obtain ⟨D,t,hd,hv',h1⟩ := ih (show 0 < ε/2 by positivity)
    obtain ⟨J,A,hj,ha,h2⟩ := hv.level ht z (show 0 < ε/2 by positivity)
    let g := fun u => if u ∈ A then z else t u
    refine ⟨D*J,g,by positivity,?_,?_⟩
    · intro u v he
      have hh := ha.mul (dvd_mul_left J D) he
      have hg := hv'.mul (dvd_mul_right D J) he
      simp only [g,hh,hg]
    have hs : {u | T u ∈ insert z s ∧ g u ≠ T u} ⊆
        {u | T u ∈ s ∧ t u ≠ T u} ∪ {u | (u ∈ A) ≠ (T u = z)} := by
      rintro u ⟨hu,h⟩
      by_cases he : (u ∈ A) = (T u = z)
      · simp only [g,he] at h
        rcases mem_insert.mp hu with h'|h'
        · simp [h'] at h
        exact Or.inl ⟨h',by split at h <;> grind⟩
      exact Or.inr he
    exact lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _)) (by linarith)

end Carries
