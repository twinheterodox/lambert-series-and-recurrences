module

public import PrimeWords.JointValues
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type} {χ : ℕ → Option α} {b C R : ℕ} {f : ℕ → ℤ}
open scoped Classical

/-- The empty word indexes the constant one. -/
def family (χ : ℕ → Option α) (b : ℕ) (x : List α) :=
  if x = [] then (1:ℝ) else ordered χ b x

theorem Sparse.zero : Sparse (fun _ => 0) 0 0 := by
  refine ⟨by simp,by simp,by simp,?_⟩
  intro p _
  simp

theorem lambert_zero (b : ℕ) : lambert b (fun _ => 0) = 0 := by simp [lambert]

theorem expressible (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (I : Finset (List α)) (q : List α → ℚ)
    (h : ∑ x ∈ I, q x • family χ b x = lambert b f) :
    (∀ x ∈ I, x ≠ [] → q x = 0) ∧ (Function.support f).Finite := by
  let J := I.filter fun x => x ≠ []
  have hn (x) (hx : x ∈ J) : x ≠ [] := (mem_filter.mp hx).2
  have hs := joint_rationality hb hc hf J (fun x => -q x) hn
  have he : (∑ x ∈ J, ((-q x:ℚ):ℝ)*ordered χ b x)+lambert b f =
      ((if [] ∈ I then q [] else 0 : ℚ):ℝ) := by
    rw [← h]
    have hq : ∑ x ∈ I, q x • family χ b x =
        (∑ x ∈ I, if x = [] then (q x:ℝ) else 0) + ∑ x ∈ J, (q x:ℝ)*ordered χ b x := by
      unfold J
      rw [sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases e : x = [] <;> simp [family,e,Rat.smul_def]
    rw [hq,sum_ite_eq']
    simp only [Rat.cast_neg,neg_mul,sum_neg_distrib]
    split <;> push_cast <;> ring
  obtain ⟨hm,ht⟩ := hs.mp ⟨_,he⟩
  exact ⟨fun x hx hn => neg_eq_zero.mp (hm x (mem_filter.mpr ⟨hx,hn⟩)),ht⟩

/-- Independence over the rationals of one and every nonempty ordered word. -/
theorem independent (hb : 2 ≤ b) (hc : Rich χ) : LinearIndependent ℚ (family χ b) := by
  rw [linearIndependent_iff']
  intro I q h
  have he := (expressible hb hc Sparse.zero I q (by rwa [lambert_zero])).1
  intro x hx
  by_cases hn : x = []
  · subst x
    rw [sum_eq_single_of_mem [] hx (fun y hy hne => by rw [he y hy hne,zero_smul])] at h
    simpa [family,Rat.smul_def] using h
  exact he _ hx hn

theorem adjoin (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (hi : (Function.support f).Infinite) :
    LinearIndependent ℚ (fun o : Option (List α) => o.casesOn' (lambert b f) (family χ b)) := by
  apply (independent hb hc).option
  intro hm
  obtain ⟨c,he⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  exact hi (expressible hb hc hf c.support c he).2

theorem different_orders (hb : 2 ≤ b) (hc : Rich χ) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) (hn : u ≠ v) :
    Irrational (ordered χ b u - ordered χ b v) := by
  rintro ⟨q,hq⟩
  let c (x : List α) : ℚ := if x=u then 1 else -1
  have h : ∀ x ∈ ({u,v}:Finset (List α)), x ≠ [] := by simp [hu,hv]
  have he := (joint_rationality hb hc Sparse.zero _ c h).mp ⟨q,by
    rw [lambert_zero,add_zero,hq]
    simp [c,hn,Ne.symm hn,sub_eq_add_neg]⟩
  simpa [c] using he.1 u (by simp)

theorem red_blue (hb : 2 ≤ b) (hc : Rich χ) {r a : α} (hn : r ≠ a) :
    Irrational (ordered χ b [r,a] - ordered χ b [a,r]) :=
  different_orders hb hc (by simp) (by simp) (by simp [hn])

end PrimeWords
