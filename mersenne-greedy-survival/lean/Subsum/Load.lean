module
public import Subsum.Hazard

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m L N v y : ℕ} {C : ℝ}

def block (D L v : ℕ) := Ico (v%D) (v%D+L)

def readSet (D m L N y : ℕ) := (sites m L N y).biUnion (block D L)

theorem block_card (D L v : ℕ) : #(block D L v) = L := by
  simp [block]

theorem read_card (D m L N y : ℕ) : #(readSet D m L N y) ≤ #(sites m L N y) * L := by
  unfold readSet
  exact card_biUnion_le.trans_eq (by simp [block_card])

theorem residue_load (hm : 0 < m) (hd : m ≤ D) (a : ℕ) :
    Thin (fun v => m < v ∧ v%D = a) (2/(m:ℝ)) := by
  have hp := hm.trans_le hd
  refine thin_of_card (by positivity) fun V => ?_
  by_cases hh : V ≤ m
  · have he : (Icc 1 V).filter (fun v => m < v ∧ v%D = a) = ∅ := by
      exact eq_empty_of_forall_notMem fun v hv =>
        (mem_filter.mp hv).2.1.not_ge ((mem_Icc.mp (mem_filter.mp hv).1).2.trans hh)
    rw [he,card_empty,Nat.cast_zero]; positivity
  have he : #((Icc 1 V).filter (fun v => m < v ∧ v%D = a)) ≤ #(range (V/D+1)) := by
    refine card_le_card_of_injOn (· / D) ?_ ?_
    · exact fun _ hv => mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hv).1).2))
    intro v hv w hw h
    change v/D = w/D at h
    have hr := (mem_filter.mp hv).2.2.trans (mem_filter.mp hw).2.2.symm
    have ht := Nat.mod_add_div v D
    rw [h,hr,Nat.mod_add_div] at ht
    exact ht.symm
  rw [card_range] at he
  have hu : m*(V/D+1) ≤ 2*V := by
    rw [Nat.mul_succ]
    have := (Nat.mul_le_mul_right (V/D) hd).trans (Nat.mul_div_le V D)
    omega
  refine (Nat.cast_le (α:=ℝ) |>.mpr he).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast hu

theorem avoided (hm : 0 < m) (hd : m ≤ D) (hc : Control (rel m L N) C)
    (A : Finset ℕ) :
    Thin (fun y => ¬Disjoint A (readSet D m L N y))
      ((#A:ℝ)*(L*(C*(2/m:ℝ)))) := by
  let f (a j : ℕ) (v : ℕ) := m < v ∧ v%D = a-j
  have he (a j : ℕ) := transfer hc (residue_load hm hd (a-j))
  have ht := thin_const (S:=A) (A:=↑(#(range L))*(C*(2/m:ℝ)))
    (f:=fun a y => ∃ j ∈ range L, hitsSome m L N (f a j) y)
    fun a _ => thin_const (f:=fun j => hitsSome m L N (f a j)) fun j _ => he a j
  rw [card_range] at ht
  refine ht.weaken ?_ le_rfl
  intro y hy
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hy
  obtain ⟨v,hv,hva⟩ := mem_biUnion.mp hb
  obtain ⟨hy,_,hr⟩ := (mem_filter.mp hv).2
  have ht := (hr.bounds hy).1
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hva
  exact ⟨a,ha,a-v%D,mem_range.mpr (by omega),v,hv,ht,by omega⟩

theorem oversized (hc : Control (rel m L N) C) {J : ℕ} (hj : 0 < J) :
    Thin (fun y => J < #(sites m L N y)) (C/J) := by
  have ht := site_mass hc
  have hC := hc.pos
  refine ⟨fun _ => flag_nn _,by positivity,fun V => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans (sum_le_sum ?_) (ht.sum V)
  intro y _
  unfold flag
  split
  · rename_i h; rw [one_mul]; exact Nat.cast_le.mpr h.le
  · rw [zero_mul]; positivity

end Subsum
