module
public import NormalLambert.Remote
public import NormalLambert.Ordinary

@[expose] public section
namespace NormalLambert
open Finset Filter
noncomputable section
open scoped Classical

def observations (U : Set ℕ) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (· ∈ U)

def Sparse (h : ℝ → ℝ) (U : Set ℕ) : Prop :=
  U.Infinite ∧ 0 ∉ U ∧ ∀ᶠ X in atTop, ((observations U X).card:ℝ) ≤ h X

variable {h : ℝ → ℝ} {U V : Set ℕ}

lemma observations_mem {n : ℕ} {X : ℝ} : n ∈ observations U X ↔ n ∈ Icc 1 ⌊X⌋₊ ∧ n ∈ U :=
  mem_filter

theorem sparse_union (hU : Sparse (fun X => h X / 2) U)
    (hV : Sparse (fun X => h X / 2) V) : Sparse h (U ∪ V) := by
  refine ⟨hU.1.mono Set.subset_union_left,fun hx => hx.elim hU.2.1 hV.2.1,?_⟩
  filter_upwards [hU.2.2,hV.2.2] with X hu hv
  have hsub : observations (U ∪ V) X ⊆ observations U X ∪ observations V X := by
    intro n hn
    obtain ⟨hn,h⟩ := observations_mem.mp hn
    exact h.elim (fun hu => mem_union_left _ (observations_mem.mpr ⟨hn,hu⟩))
      (fun hv => mem_union_right _ (observations_mem.mpr ⟨hn,hv⟩))
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  linarith

/-- Budget the entire finite batch before placing even its first point.
This requires no monotonicity of h. -/
theorem sparse_batches (hh : Tendsto h atTop atTop) (D : ℕ)
    (P : ℕ → Finset ℕ → Prop)
    (hp : ∀ i, ∃ B : ℕ, ∀ N : ℕ, ∃ L : Finset ℕ,
      L.card ≤ B ∧ (∀ n ∈ L, N < n) ∧ P i L) :
    ∃ U, Sparse h U ∧ (∀ n, 0 < n → n ≤ D → n ∈ U) ∧
      ∀ i, ∃ L : Finset ℕ, ↑L ⊆ U ∧ P i L := by
  choose B hb using hp
  let budget (i : ℕ) := D + ∑ j ∈ range (i+1), (B j+1)
  have steps (i : ℕ) : ∃ S : Finset ℕ, S.card ≤ B i+1 ∧
      (∃ L : Finset ℕ, L ⊆ S ∧ P i L) ∧ (∃ m ∈ S, i < m) ∧
      ∀ n ∈ S, i < n ∧ ∀ X : ℝ, n ≤ X → (budget i:ℝ) ≤ h X := by
    obtain ⟨z,hz⟩ := eventually_atTop.mp (tendsto_atTop.mp hh (budget i))
    obtain ⟨k,hk⟩ := exists_nat_gt z
    obtain ⟨L,hl,hn,hP⟩ := hb i (i+k)
    refine ⟨insert (i+k+1) L,(card_insert_le _ _).trans (Nat.add_le_add_right hl _),
      ⟨L,subset_insert _ _,hP⟩,⟨_,mem_insert_self _ _,by omega⟩,?_⟩
    intro n h
    have hn' : i+k < n := by
      rcases mem_insert.mp h with rfl|hm
      · omega
      · exact hn n hm
    exact ⟨by omega,fun X hX => hz X (hk.le.trans ((Nat.cast_le.mpr (by omega : k ≤ n)).trans hX))⟩
  choose S hs using steps
  let U : Set ℕ := {n | (0 < n ∧ n ≤ D) ∨ ∃ i, n ∈ S i}
  refine ⟨U,⟨?_,?_,?_⟩,fun n h1 h2 => Or.inl ⟨h1,h2⟩,?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro i
    obtain ⟨m,hm,hlt⟩ := (hs i).2.2.1
    exact ⟨m,Or.inr ⟨i,hm⟩,hlt⟩
  · rintro (h|⟨i,hi⟩)
    · exact (lt_irrefl _) h.1
    · exact Nat.not_lt_zero _ ((hs i).2.2.2 _ hi).1
  · filter_upwards [tendsto_atTop.mp hh (budget 0)] with X hx
    let Z := (range (⌊X⌋₊+1)).filter fun i => (budget i : ℝ) ≤ h X
    have hz : Z.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hx⟩⟩
    let m := Z.max' hz
    have hm : (budget m:ℝ) ≤ h X := (mem_filter.mp (max'_mem Z hz)).2
    refine le_trans (Nat.cast_le.mpr ?_) hm
    have hsub : observations U X ⊆ Icc 1 D ∪ (range (m+1)).biUnion S := by
      intro n hn
      obtain ⟨hI,hU⟩ := observations_mem.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
      rcases hU with h|⟨i,hi⟩
      · exact mem_union_left _ (mem_Icc.mpr ⟨hlo,h.2⟩)
      have h := (hs i).2.2.2 n hi
      have hX := (Nat.le_floor_iff (show 0 ≤ X from by
        by_contra! hneg
        rw [Nat.floor_of_nonpos hneg.le] at hhi
        omega)).mp hhi
      have him : i ≤ m := le_max' Z i (mem_filter.mpr
        ⟨mem_range.mpr (by have := h.1; omega),h.2 X hX⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hi⟩)
    refine ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add ?_
      (card_biUnion_le.trans (sum_le_sum (fun j _ => (hs j).1))))
    simp
  · intro i
    obtain ⟨L,hl,hP⟩ := (hs i).2.1
    exact ⟨L,fun _ hn => Or.inr ⟨i,hl hn⟩,hP⟩

theorem sparsify {α : Type} [Countable α] [Nonempty α] (hh : Tendsto h atTop atTop)
    (D : ℕ) (P : α → Finset ℕ → Prop)
    (hp : ∀ i, ∃ B : ℕ, ∀ N : ℕ, ∃ L : Finset ℕ,
      L.card ≤ B ∧ (∀ n ∈ L, N < n) ∧ P i L) :
    ∃ U, Sparse h U ∧ (∀ n, 0 < n → n ≤ D → n ∈ U) ∧
      ∀ i, ∃ L : Finset ℕ, ↑L ⊆ U ∧ P i L := by
  obtain ⟨e,he⟩ := exists_surjective_nat α
  obtain ⟨U,hu,hd,hU⟩ := sparse_batches hh D (fun i => P (e i)) (fun i => hp (e i))
  exact ⟨U,hu,hd,fun i => by obtain ⟨j,rfl⟩ := he i; exact hU j⟩

end
end NormalLambert
