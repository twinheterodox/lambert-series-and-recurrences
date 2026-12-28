module
public import Carries.Switch
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

namespace Pool
open scoped Classical

structure Groups (K : ℕ) where
  gate : Finset ℕ
  part : Fin K → Finset ℕ
  apart : ∀ i, Disjoint gate (part i)
  sep : ∀ i j, i ≠ j → Disjoint (part i) (part j)

namespace Groups
variable {K : ℕ} (a : Groups K)
def pool := a.gate ∪ univ.biUnion a.part

def coeff (s : Finset ℕ) :=
  (1-sign s)/2 + ∑ i, edge s a.gate (a.part i)

def choose (s : Finset ℕ) : Prop := a.coeff s = 1

def W (t : Finset ℕ) := hit t a.gate * ∑ i, hit t (a.part i)

theorem unique (s : Finset ℕ) (i j : Fin K)
    (hi : flip s a.gate (a.part i)) (hj : flip s a.gate (a.part j)) :
    i = j := by
  obtain ⟨p, hp, hn⟩ := not_subset.mp hi.2.1
  by_contra h
  exact disjoint_left.mp (a.sep i j h)
    ((mem_union.mp (hi.1 hp)).resolve_left hn) ((mem_union.mp (hj.1 hp)).resolve_left hn)

theorem choices (s : Finset ℕ) : a.coeff s = 0 ∨ a.coeff s = 1 := by
  unfold coeff
  by_cases h : ∃ i, flip s a.gate (a.part i)
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem (f := fun j => edge s a.gate (a.part j)) i (mem_univ i) (fun j _ hn => ite_eq_right
      (fun hj => hn (a.unique s j i hj hi)))]
    rw [edge, ite_eq_left hi]
    rcases sign_cases s with hs|hs <;> norm_num [hs]
  push Not at h
  simp only [edge, h, ↓reduceIte, sum_const_zero, add_zero]
  rcases sign_cases s with hs|hs <;> norm_num [hs]

theorem no_empty : ¬a.choose ∅ := by
  simp [choose, coeff, sign, edge, flip]

theorem singleton (p : ℕ) : a.choose {p} := by
  have h (i : Fin K) : ¬flip {p} a.gate (a.part i) := by
    simp only [flip, singleton_subset_iff, mem_union]
    tauto
  simp [choose, coeff, sign, edge, h]

def base (t : Finset ℕ) : ℝ := if t = ∅ then 0 else 2^(t.card-1)

theorem base_sum (t : Finset ℕ) :
    ∑ s ∈ t.powerset, (1-sign s)/2 = base t := by
  have hs := alt_sum t t
  have he : ∑ s ∈ t.powerset, sign s = 1 - hit t t :=
    Eq.trans (sum_congr rfl fun s h => (ite_eq_left (mem_powerset.mp h)).symm) hs
  rw [← sum_div, sum_sub_distrib, he, sum_const, nsmul_eq_mul, card_powerset]
  simp only [hit,inter_self,base]
  split
  · subst t; norm_num
  rename_i hn
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  push_cast
  rw [show (2:ℝ)^t.card = 2^(t.card-1)*2 by rw [← pow_succ, Nat.sub_add_cancel hp]]
  ring

theorem formula (t : Finset ℕ) :
    ∑ s ∈ t.powerset, a.coeff s = base t + a.W t := by
  simp only [coeff,sum_add_distrib,base_sum]
  rw [sum_comm (s := t.powerset), W, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => edge_sum t _ _ (a.apart i))

end Groups
end Pool

end Carries
