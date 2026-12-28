module
public import Carries.Basic
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace Carries.Pool
open Finset
open scoped Classical

def sign (s : Finset ℕ) := (-1:ℝ) ^ s.card

def alt (s g : Finset ℕ) : ℝ := if s ⊆ g then sign s else 0

def hit (t g : Finset ℕ) : ℝ := if t ∩ g = ∅ then 0 else 1

def flip (s g u : Finset ℕ) : Prop := s ⊆ g ∪ u ∧ ¬s ⊆ g ∧ ¬s ⊆ u

def edge (s g u : Finset ℕ) := if flip s g u then sign s else 0

theorem edge_alt (s g u : Finset ℕ) (h : Disjoint g u) :
    edge s g u = alt s (g ∪ u) - alt s g - alt s u + alt s ∅ := by
  have h1 : s ⊆ g → s ⊆ g ∪ u := fun a => a.trans subset_union_left
  have h2 : s ⊆ u → s ⊆ g ∪ u := fun a => a.trans subset_union_right
  have h3 : s ⊆ ∅ ↔ s ⊆ g ∧ s ⊆ u := by
    rw [← disjoint_iff_inter_eq_empty.mp h, subset_inter_iff]
  unfold edge alt
  simp only [h3]
  unfold flip
  split_ifs <;> first | ring1 | tauto

theorem alt_sum (t g : Finset ℕ) :
    ∑ s ∈ t.powerset, alt s g = 1 - hit t g := by
  have he : t.powerset.filter (· ⊆ g) = (t ∩ g).powerset := by
    ext s
    simp only [mem_filter,mem_powerset,subset_inter_iff]
  rw [show (∑ s ∈ t.powerset, alt s g) = ∑ s ∈ (t ∩ g).powerset, sign s by
    simp only [alt, ← sum_filter, he]]
  have ha := congrArg (Int.cast (R := ℝ)) (sum_powerset_neg_one_pow_card (x := t ∩ g))
  push_cast at ha
  unfold sign hit
  rw [ha]
  split <;> norm_num

theorem edge_sum (t g u : Finset ℕ) (h : Disjoint g u) :
    ∑ s ∈ t.powerset, edge s g u = hit t g * hit t u := by
  simp only [fun s => edge_alt s g u h, sum_add_distrib, sum_sub_distrib, alt_sum]
  unfold hit
  simp only [inter_union_distrib_left, union_eq_empty]
  simp only [inter_empty, ↓reduceIte]
  by_cases hg : t ∩ g = ∅ <;> by_cases hu : t ∩ u = ∅ <;> simp [hg, hu]

theorem sign_cases (s : Finset ℕ) : sign s = 1 ∨ sign s = -1 := by
  unfold sign
  induction s.card with
  | zero => simp
  | succ k ih => rw [pow_succ]; rcases ih with h | h <;> simp [h]

end Carries.Pool
