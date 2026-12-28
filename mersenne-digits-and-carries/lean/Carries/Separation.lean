module
public import Carries.Cylinder

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal

theorem separate_mod {α : Type*} [TopologicalSpace α] {K : Set α} (hk : IsCompact K)
    {f g : α → Cut} (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ x ∈ K, f x ≠ g x) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ K, ¬ Same d (f x) (g x) := by
  let U (n : ℕ) := {x | res (n+1) (Nat.succ_pos _) (f x) ≠ res (n+1) (Nat.succ_pos _) (g x)}
  have ho (n) : IsOpen (U n) := (isClosed_eq
    ((res_continuous _ _).comp hf) ((res_continuous _ _).comp hg)).isOpen_compl
  have hu : K ⊆ ⋃ n, U n := by
    intro x hx
    by_contra hh
    apply hne _ hx
    apply Subtype.ext
    funext n
    by_contra hn
    exact hh (Set.mem_iUnion.mpr ⟨n,hn⟩)
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U ho hu
  let d := ∏ n ∈ s, (n+1)
  have hd : 0 < d := prod_pos fun _ _ => Nat.succ_pos _
  refine ⟨d,hd,fun x hx he => ?_⟩
  obtain ⟨n,hn,h⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact h (he.mono hd (dvd_prod_of_mem (fun n => n+1) hn) (Nat.succ_pos _))

theorem cylinder_between {K L : Set Cut} (hk : IsCompact K) (hl : IsCompact L)
    (hd : Disjoint K L) :
    ∃ (d : ℕ) (A : Set Cut), 0 < d ∧ K ⊆ A ∧ Disjoint A L ∧ Cyl d (· ∈ A) := by
  obtain ⟨d,hp,hn⟩ := separate_mod (hk.prod hl) continuous_fst continuous_snd
    (fun x hx => Set.disjoint_iff_forall_ne.mp hd hx.1 hx.2)
  let A := {u | ∃ v ∈ K, res d hp v = res d hp u}
  refine ⟨d,A,hp,fun v hv => ⟨v,hv,rfl⟩,Set.disjoint_left.mpr ?_,?_⟩
  · rintro u ⟨v,hv,he⟩ hu
    exact hn (v,u) ⟨hv,hu⟩ (fun _ => he)
  intro u v hs
  change (∃ x ∈ K, res d hp x = res d hp u) = (∃ x ∈ K, res d hp x = res d hp v)
  rw [hs hp]

lemma Cyl.measurableSet {d : ℕ} {s : Set Cut} (hf : Cyl d (· ∈ s)) (hd : 0 < d) :
    MeasurableSet s := by
  let f := fun u => decide (u ∈ s)
  have hc : Cyl d f := by
    intro u v he
    simp only [f,hf he]
  simpa [f] using (isClosed_eq (hc.cont hd) (continuous_const (y := true))).measurableSet

instance : μ.Regular := by unfold μ; infer_instance

lemma approximate_set {A : Set Cut} (ha : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Set Cut), 0 < d ∧ Cyl d (· ∈ s) ∧
      μ {u | (u ∈ A) ≠ (u ∈ s)} ≤ ENNReal.ofReal ε := by
  have he : ENNReal.ofReal (ε/2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨K,hK,hk,hl⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top μ _) he
  obtain ⟨L,hL,hl',hr⟩ := ha.compl.exists_isCompact_sdiff_lt (measure_ne_top μ _) he
  obtain ⟨d,s,hp,hs,hn,hs'⟩ := cylinder_between hk hl'
    (Set.disjoint_left.mpr fun _ hu hv => hL hv (hK hu))
  refine ⟨d,s,hp,hs',?_⟩
  have hsub : {u | (u ∈ A) ≠ (u ∈ s)} ⊆ A \ K ∪ Aᶜ \ L := by
    intro u hu
    by_cases h : u ∈ A
    · exact Or.inl ⟨h,fun hk => hu (propext (iff_of_true h (hs hk)))⟩
    exact Or.inr ⟨h,fun h' => hu (propext (iff_of_false h
      (fun he => Set.disjoint_left.mp hn he h')))⟩
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hl.le hr.le).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end Carries
