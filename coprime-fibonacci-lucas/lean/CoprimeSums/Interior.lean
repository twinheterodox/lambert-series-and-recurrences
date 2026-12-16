module

public import CoprimeSums.Supply

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

variable {ι F : Type}

def digit [AddCommMonoid F] (S : Set ℕ) (q : ℕ) (color : ℕ → ι) (f : ι → ℕ → F) (k : ℕ) :=
  ∑ n ∈ divs S k, f (color n) (k % q)

namespace World
variable {w : World} {q r R : ℕ} {color : ℕ → ι} {a : ι} {x : ℕ → ℕ}

def record (w : World) (color : ℕ → ι) (N j : ℕ) (u : ι) :=
  #((divs w.rest (N+j)).filter fun n => color n = u)

theorem record_sum [Fintype ι] {N : ℕ} (h : w.Draw N) (color : ℕ → ι) :
    ∑ j ∈ Icc 1 w.H, ∑ u, w.record color N j u ≤ 2310*w.H*(w.m+1) := by
  refine le_trans (le_of_eq ?_) h.total
  refine sum_congr rfl fun j _ => ?_
  unfold record
  exact (sum_card_fiberwise_eq_card_filter (divs w.rest (N+j)) univ color).trans (by simp)

def fiber (w : World) (tag : ℕ → ℕ) (p : ℕ) := w.large.filter fun n => tag n = p

theorem Batch.parts (v : w.Batch q r R color a x) {d : ℕ} (hd : d ∈ w.rows q)
    {j : ℕ} (hj : j ∈ Icc 1 (w.H/d)) :
    divs w.S (v.N/d+j) = ((w.fixedSet.filter fun n => n ∣ j) ∪
      w.fiber v.tag (d*j)) ∪ divs w.rest (v.N+d*j) := by
  have hd' := row_range hd
  have hp := (mem_Icc.mp hd').1
  have hj' := mem_Icc.mp hj
  have hm : d*j ∈ Icc 1 w.H := mem_Icc.mpr ⟨Nat.mul_pos hp hj'.1,
    (Nat.mul_le_mul_left _ hj'.2).trans (Nat.mul_div_le _ _)⟩
  ext n
  rw [mem_divs (Nat.add_pos_right _ hj'.1),mem_union,mem_union,mem_filter,
    fiber,mem_filter,mem_divs (Nat.add_pos_left v.arrangement.pos _)]
  by_cases hn : n ∈ w.T
  · obtain ⟨hs,hx⟩ := (w.init n).mp hn
    have h0 : n ∉ w.rest := fun h => h.2.1.not_ge hx
    by_cases hl : n ∈ w.large
    · have hf : n ∉ w.fixedSet := fun h => (mem_sdiff.mp h).2 hl
      simp [hs,h0,hl,hf,v.arrangement.mark hd' hl (mem_Icc.mp hm).2]
    have hf : n ∈ w.fixedSet := mem_sdiff.mpr ⟨hn,hl⟩
    simp [hs,h0,hl,hf,v.arrangement.fixed hd' hf]
  have hl : n ∉ w.large := fun h => hn (w.large_sub h)
  have hf : n ∉ w.fixedSet := fun h => hn (mem_sdiff.mp h).1
  simp only [hl,hf,false_and,false_or]
  refine ⟨fun h => (v.arrangement.other hd' (n := n) ⟨h.1,
    lt_of_not_ge fun h' => hn ((w.init n).mpr ⟨h.1,h'⟩)⟩ hm).mp h.2,?_⟩
  intro h
  exact ⟨h.1.1,(v.arrangement.other hd' (n := n) ⟨h.1.1,h.1.2.1⟩ hm).mpr h⟩

theorem Batch.coefficient [Fintype ι] [Field F] (v : w.Batch q r R color a x)
    (hq : q ∈ Icc 1 w.D) (f : ι → ℕ → F) {d : ℕ} (hd : d ∈ w.rows q)
    {j : ℕ} (hj : j ∈ Icc 1 (w.H/d)) :
    digit w.S q color f (v.N/d+j) =
      (∑ n ∈ w.fixedSet with n ∣ j, f (color n) (j%q)) +
      #(w.fiber v.tag (d*j)) * f a (j%q) +
      ∑ u, w.record color v.N (d*j) u * f u (j%q) := by
  have hp := v.arrangement.period (row_range hd) hq
  have hm : (v.N/d+j)%q = j%q := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp]; simp
  have hu : d*j ≤ w.H := (Nat.mul_le_mul_left _ (mem_Icc.mp hj).2).trans (Nat.mul_div_le _ _)
  have hk : d*j < 4*w.H^3 := by
    have := w.hh
    have : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
    omega
  have hd1 : Disjoint (w.fixedSet.filter fun n => n ∣ j) (w.fiber v.tag (d*j)) := by
    rw [disjoint_left]
    exact fun n h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
  have hd2 : Disjoint (w.fixedSet.filter (fun n => n ∣ j) ∪ w.fiber v.tag (d*j))
      (divs w.rest (v.N+d*j)) := by
    rw [disjoint_left]
    intro n hn he
    have hh : n ∈ w.T := (mem_union.mp hn).elim
      (fun h => (mem_sdiff.mp (mem_filter.mp h).1).1)
      (fun h => w.large_sub (mem_filter.mp h).1)
    exact ((mem_divs (Nat.add_pos_left v.arrangement.pos _)).mp he).1.2.1.not_ge
      ((w.init n).mp hh).2
  rw [digit, v.parts hd hj, sum_union hd2,sum_union hd1,hm]
  congr 1
  · congr 1
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hl,he⟩ := mem_filter.mp hn
    rw [(v.marks.row _ hk n hl he).1]
  · have hh := sum_fiberwise_of_maps_to' (s := divs w.rest (v.N+d*j)) (t := univ)
      (g := color) (fun _ _ => mem_univ _) (fun u => f u (j%q))
    simpa only [sum_const,nsmul_eq_mul,record] using hh.symm

end World
end CoprimeSums
