module
public import Subsum.Packing
public import Subsum.Scale
public import Subsum.Bits

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped symmDiff Classical
variable {D m L N J n y i j r : ℕ} {b A : Finset ℕ}

theorem at_site (hi : i ∈ sites m L N y) : m < i ∧ i ≤ N := by
  obtain ⟨_,hm,hn,hr⟩ := mem_filter.mp hi
  exact ⟨(hr.bounds hm).1,(hr.bounds hm).2.trans hn⟩

theorem Usable.inner (hy : Usable D m L N J n y) (hi : i ∈ sites m L N y) :
    m < i%D ∧ i%D+L ≤ D := by
  by_contra! bad
  exact hy.safe ⟨i,hi,.inl ⟨(at_site hi).1,by omega⟩⟩

theorem Usable.distinct (hy : Usable D m L N J n y) (hi : i ∈ sites m L N y)
    (hr : r ≤ L) (hj : j < i) (hh : Reach m i r j) :
    Disjoint (block D L i) (block D L j) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  have hc := mem_Ico.mp ha
  have hd := mem_Ico.mp hb
  have he : j%D ≤ i%D+L := by omega
  refine hy.safe ⟨i,hi,.inr ⟨(at_site hi).1,(at_site hi).2,j,hj,hh.extend hr,
    i%D+L-j%D,by omega,?_⟩⟩
  exact ((Nat.mod_modEq i D).symm.add_right L).trans
    (by
      have h := (Nat.mod_modEq j D).add_right (i%D+L-j%D)
      rwa [Nat.add_sub_of_le he] at h)

def observe (D L : ℕ) (F : ℕ → ℝ) (s : ℕ → Bool) (A : Finset ℕ) (v : ℕ) :=
  F v + (if s v then -piece A (v%D) L else piece A (v%D) L)

variable {F : ℕ → ℝ} {s : ℕ → Bool} {Ω : Finset (Finset ℕ)}

theorem unchanged (h : Disjoint b (block D L i)) :
    observe D L F s (A ∆ b) i = observe D L F s A i := by
  have h' : piece (A ∆ b) (i%D) L = piece A (i%D) L := by
    refine piece_eq fun t ht => ?_
    have hh : t ∉ b := disjoint_right.mp h ht
    simp [mem_symmDiff,hh]
  rw [observe,observe,h']

def Free (Ω : Finset (Finset ℕ)) (W : Finset ℕ) : Prop :=
  ∀ A ∈ Ω, ∀ b ⊆ W, A ∆ b ∈ Ω

theorem mask_clean (hy : Usable D m L N J n y) (hm : m < y) (hn : y ≤ N)
    (hf : Free Ω (readSet D m L N y)) :
    clean Ω (observe D L F s) m L y L := by
  intro v r hr ht
  have hv := site_mem hm hn (ht v (.root ..))
  have closed (b) (hb : b ∈ (block D L v).powerset) : Set.MapsTo (· ∆ b) Ω Ω :=
    fun A ha => hf A ha b (Subset.trans (mem_powerset.mp hb) (subset_biUnion_of_mem _ hv))
  refine ⟨(block D L v).powerset,fun b A => A ∆ b,by rw [card_powerset,block_card],?_,?_,?_⟩
  · intro b hb
    exact ⟨closed b hb,(symmDiff_left_injective b).injOn,
      fun A ha => ⟨_,closed b hb ha,symmDiff_symmDiff_cancel_right ..⟩⟩
  · intro A _ b hb i hi hh
    exact unchanged (Disjoint.mono_left (mem_powerset.mp hb) (hy.distinct hv hr hi hh))
  intro A _ b hb d hd
  have he : |observe D L F s (A ∆ b) v - observe D L F s (A ∆ d) v| =
      |piece (A ∆ b) (v%D) L - piece (A ∆ d) (v%D) L| := by
    unfold observe
    split <;> simp only [add_sub_add_left_eq_sub,neg_sub_neg,abs_sub_comm]
  rw [he]
  constructor
  · have h₁ := piece_bounds (A ∆ b) (v%D) L
    have h₂ := piece_bounds (A ∆ d) (v%D) L
    exact abs_le.mpr (by constructor <;> linarith [up L])
  · intro h
    by_contra! hh
    apply h
    ext t
    by_cases hx : t ∈ block D L v
    · have hv' := piece_close hh t hx
      rw [mem_symmDiff,mem_symmDiff] at hv'
      tauto
    · simp [show t ∉ b from fun h => hx (mem_powerset.mp hb h),
        show t ∉ d from fun h => hx (mem_powerset.mp hd h)]

end Subsum
