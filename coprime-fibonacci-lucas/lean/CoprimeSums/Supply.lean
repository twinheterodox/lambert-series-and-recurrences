module

public import CoprimeSums.Paint
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
open scoped Classical
variable {w : World} {q r R : ℕ} {ι : Type} [Fintype ι]

def stocked (w : World) (ι : Type) [Fintype ι] : Prop :=
  11*w.H^3 + Fintype.card ι*(w.H*2^(w.H/2)) < 2^w.H

theorem abundant (w : World) (color : ℕ → ι) (h : w.stocked ι) :
    ∃ a : ι, w.H*2^(w.H/2) ≤ #(w.large.filter fun n => color n = a) ∧
      ∃ n ∈ w.large, color n = a := by
  have hn : #w.fixedSet = #w.T - #w.large := card_sdiff_of_subset w.large_sub
  have hb := w.fixed_num
  have hw := w.size
  unfold stocked at h
  have hs : #(univ : Finset ι) * (w.H*2^(w.H/2)) < #w.large := by
    rw [card_univ]
    omega
  obtain ⟨a,_,ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := color) (fun _ _ => mem_univ _) hs
  obtain ⟨n,hf⟩ := card_pos.mp (Nat.zero_lt_of_lt ha)
  exact ⟨a,ha.le,n,mem_filter.mp hf⟩

theorem sum_capacity {x : ℕ → ℕ} (hr : 0 < R)
    (hx : ∀ d ∈ w.rows q, x d < w.capacity q R d) :
    ∑ d ∈ w.rows q, x d ≤ w.H*2^(w.H/2) := by
  have hn : #(w.rows q) ≤ w.H :=
    (card_filter_le _ _).trans (by simpa using w.hd)
  calc
    _ ≤ ∑ _d ∈ w.rows q, 2^(w.H/2) := by
      refine sum_le_sum fun d hd => (hx d hd).le.trans (Nat.pow_le_pow_right (by decide) ?_)
      have hp := (mem_Icc.mp (row_range hd)).1
      have hm : 2 ≤ margin q := by unfold margin; omega
      exact Nat.div_le_div_left (hm.trans ((Nat.le_mul_of_pos_right _ hr).trans
        (Nat.le_mul_of_pos_right _ hp))) (by decide)
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hn

structure Batch (w : World) (q r R : ℕ) (color : ℕ → ι) (a : ι) (x : ℕ → ℕ) where
  N : ℕ
  tag : ℕ → ℕ
  marks : w.Painted q r color a x tag
  arrangement : w.Scheduled tag N
  spread : w.spaced (avoidFactor q) (margin q) R tag

omit [Fintype ι] in
theorem Fit.assign {color : ℕ → ι} {a : ι} (h : w.Fit q r)
    (ha : w.H*2^(w.H/2) ≤ #(w.large.filter fun n => color n = a))
    (hr : 0 < R) (x : ℕ → ℕ) (hx : ∀ d ∈ w.rows q, x d < w.capacity q R d) :
    Nonempty (w.Batch q r R color a x) := by
  obtain ⟨tag,ht⟩ := h.paint x ((sum_capacity hr hx).trans ha)
  obtain ⟨N,hn⟩ := w.schedule tag ht.lim
  exact ⟨⟨N,tag,ht,hn,ht.spread h hr hx⟩⟩

end World
end CoprimeSums
