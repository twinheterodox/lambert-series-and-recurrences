module
public import Carries.Miss
public import Carries.Block

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

namespace Pool
open scoped Classical

def Sized (Y : ℕ) (r : ℝ) (g : Finset ℕ) :=
  primeSet g ∧ Above Y g ∧ r ≤ mass g ∧ mass g ≤ r+1

lemma private_groups (Y : ℕ) {r : ℝ} (hr : 0 < r) (K : ℕ) :
    ∃ f : Fin K → Finset ℕ, (∀ i, Sized Y r (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  induction K with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ K ih =>
    obtain ⟨f,hf,hp⟩ := ih
    let s := univ.biUnion f
    obtain ⟨g,hg,ha,h1,h2⟩ := fresh hr (max Y (s.sup id))
    have hd (i : Fin K) : Disjoint g (f i) := by
      apply disjoint_left.mpr
      intro p h h'
      exact (not_lt_of_ge (le_sup (f := id) (show p ∈ s from
        mem_biUnion.mpr ⟨i,mem_univ _,h'⟩))) ((le_max_right _ _).trans_lt (ha p h))
    refine ⟨Fin.cons g f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨hg,fun _ h => (le_max_left _ _).trans_lt (ha _ h),h1,h2⟩
      | succ i => simpa using hf i
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ] <;>
      first | exact fun h => (h rfl).elim | exact fun _ => hd _ |
              exact fun _ => (hd _).symm | exact fun h => hp _ _ (fun e => h (congrArg Fin.succ e))

namespace Groups
variable {K : ℕ} (a : Groups K)

lemma gate_sub : a.gate ⊆ a.pool := subset_union_left
lemma part_sub (i : Fin K) : a.part i ⊆ a.pool := fun _ h =>
  mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)

lemma all_of {R : ℕ → Prop} (hg : ∀ p ∈ a.gate, R p)
    (hi : ∀ i, ∀ p ∈ a.part i, R p) : ∀ p ∈ a.pool, R p := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · exact hg _ h
  obtain ⟨i,_,h⟩ := mem_biUnion.mp h
  exact hi i _ h

lemma pool_mass : mass a.pool = mass a.gate + ∑ i, mass (a.part i) := by
  have hd : Disjoint a.gate (univ.biUnion a.part) := by
    apply disjoint_left.mpr
    intro p h h'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (a.apart i) h hi
  unfold mass pool
  rw [sum_union hd, sum_biUnion (fun i _ j _ hij => a.sep i j hij)]

def Ready (Y : ℕ) (r δ : ℝ) :=
  Sized Y r a.gate ∧ (∀ i, Sized Y r (a.part i)) ∧
  ∀ p ∈ a.gate, ∀ i, (span (a.part i):ℝ) ≤ δ * p

lemma gather (Y K : ℕ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ a : Groups K, a.Ready Y r δ := by
  obtain ⟨f,hf,hp⟩ := private_groups Y hr K
  let s := univ.biUnion f
  obtain ⟨N,hN⟩ := exists_nat_gt ((span s:ℝ)/δ)
  obtain ⟨g,hg,ha,h1,h2⟩ := fresh hr (max (max N Y) (s.sup id))
  have hd (i : Fin K) : Disjoint g (f i) := by
    apply disjoint_left.mpr
    intro p h h'
    exact (not_lt_of_ge (le_sup (f := id) (show p ∈ s from
      mem_biUnion.mpr ⟨i,mem_univ _,h'⟩))) ((le_max_right _ _).trans_lt (ha p h))
  refine ⟨⟨g,f,hd,hp⟩, ⟨hg,fun _ h => (le_max_right N Y).trans_lt
    ((le_max_left _ _).trans_lt (ha _ h)),h1,h2⟩,hf,?_⟩
  have hpr : primeSet s := by
    intro p h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (hf i).1 p hi
  intro p h i
  have hn : N < p := (le_max_left N Y).trans_lt ((le_max_left _ _).trans_lt (ha _ h))
  have hle : span (f i) ≤ span s := Nat.le_of_dvd (span_pos hpr)
    (span_dvd (fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
  rw [mul_comm]
  exact (Nat.cast_le.mpr hle).trans ((div_lt_iff₀ hδ).mp
    (hN.trans (Nat.cast_lt.mpr hn))).le

end Groups
end Pool

end Carries
