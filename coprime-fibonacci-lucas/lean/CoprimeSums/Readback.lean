module

public import CoprimeSums.Interior

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

variable {F ι : Type} [Field F]

def Recur (α : F) (b T : ℕ → F) : Prop := ∀ n, T (n+1) = α*T n - b (n+1)

theorem at_exception {α : F} (ha : α ≠ 0) {b T : ℕ → F} (h : Recur α b T)
    {m n p L : ℕ} (hs : T m = T n) (he : T (m+L) = T (n+L))
    (hp : p ∈ Icc 1 L)
    (ho : ∀ j ∈ Icc 1 L, j ≠ p → b (m+j) = b (n+j)) :
    b (m+p) = b (n+p) := by
  have h1 (k : ℕ) (hk : k < p) : T (m+k) = T (n+k) := by
    induction k with
    | zero => simpa using hs
    | succ k ih =>
      have := (mem_Icc.mp hp).2
      rw [← Nat.add_assoc,← Nat.add_assoc,h,h,ih (by omega),Nat.add_assoc m,
        Nat.add_assoc n,ho _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)]
  have h2 (k : ℕ) (hp' : p ≤ k) (hk : k ≤ L) : T (m+k) = T (n+k) := by
    induction hk using Nat.decreasingInduction with
    | self => exact he
    | of_succ k hk ih =>
      have hu := ih (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc,h,h,Nat.add_assoc m,Nat.add_assoc n,
        ho _ (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega)] at hu
      exact mul_left_cancel₀ ha (sub_left_inj.mp hu)
  have hz := h2 p le_rfl (mem_Icc.mp hp).2
  have := (mem_Icc.mp hp).1
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  rw [Nat.succ_eq_add_one,← Nat.add_assoc,← Nat.add_assoc,h,h,h1 s (by omega)] at hz
  rw [Nat.succ_eq_add_one,← Nat.add_assoc,← Nat.add_assoc]
  exact sub_right_inj.mp hz

namespace World
open scoped Classical
variable {w : World} {q r R : ℕ} {color : ℕ → ι} {a : ι} {x y : ℕ → ℕ}

theorem read_unique [Fintype ι] [CharZero F]
    (u : w.Batch q r R color a x) (v : w.Batch q r R color a y)
    (hf : w.Fit q r) (hq : q ∈ Icc 1 w.D)
    (f : ι → ℕ → F) (ha : f a (r%q) ≠ 0) {α : F} (hα : α ≠ 0) {T : ℕ → F}
    (hT : Recur α (digit w.S q color f) T)
    (hs : ∀ d ∈ w.rows q, T (u.N/d) = T (v.N/d))
    (he : ∀ d ∈ w.rows q, T (u.N/d+w.H/d) = T (v.N/d+w.H/d))
    (hr : ∀ j ∈ Icc 1 w.H, ∀ i, w.record color u.N j i = w.record color v.N j i) :
    ∀ d ∈ w.rows q, x d = y d := by
  intro d hd
  by_contra hn
  let U := (w.rows q).filter fun e => x e ≠ y e
  have hu : U.Nonempty := ⟨d,mem_filter.mpr ⟨hd,hn⟩⟩
  let e := U.max' hu
  have hein : e ∈ U := max'_mem U hu
  obtain ⟨hey,hne⟩ := mem_filter.mp hein
  have hp := (mem_Icc.mp (row_range hey)).1
  let p := w.node q r e
  have hpos : p ∈ Icc 1 (w.H/e) := mem_Icc.mpr ⟨(hf.at_node e).1,
    (Nat.le_div_iff_mul_le hp).mpr (by
      rw [mul_comm]
      have hx := (hf.place hey).2.1
      change w.loc q r e ≤ w.H
      omega)⟩
  have hm {j : ℕ} (hj : j ∈ Icc 1 (w.H/e)) : e*j ∈ Icc 1 w.H := mem_Icc.mpr
    ⟨Nat.mul_pos hp (mem_Icc.mp hj).1,(Nat.mul_le_mul_left _ (mem_Icc.mp hj).2).trans
      (Nat.mul_div_le _ _)⟩
  have oth (j : ℕ) (hj : j ∈ Icc 1 (w.H/e)) (hjp : j ≠ p) :
      digit w.S q color f (u.N/e+j) = digit w.S q color f (v.N/e+j) := by
    have ht : e*j < 4*w.H^3 := by
      have := (mem_Icc.mp (hm hj)).2
      have := w.hh
      have : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
      omega
    have heq : #(w.fiber u.tag (e*j)) = #(w.fiber v.tag (e*j)) := by
      by_cases hloc : ∃ l ∈ w.rows q, w.loc q r l = e*j
      · obtain ⟨l,hl,hloc⟩ := hloc
        have hdv := (hf.separate hey l).mp (by rw [hloc]; exact dvd_mul_right _ _)
        have hl' : e < l := lt_of_le_of_ne (Nat.le_of_dvd (mem_Icc.mp (row_range hl)).1 hdv)
          (by rintro rfl; exact hjp (Nat.eq_of_mul_eq_mul_left hp hloc.symm))
        rw [← hloc,fiber,fiber,u.marks.count _ hl,v.marks.count _ hl]
        exact by_contradiction fun hh => hl'.not_ge
          (le_max' U l (mem_filter.mpr ⟨hl,hh⟩))
      have none {z : ℕ → ℕ} (t : w.Batch q r R color a z) : w.fiber t.tag (e*j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro n hh
        exact hloc (t.marks.row _ ht n (mem_filter.mp hh).1 (mem_filter.mp hh).2).2
      rw [none u,none v]
    rw [u.coefficient hq f hey hj,v.coefficient hq f hey hj,heq]
    simp_rw [hr _ (hm hj)]
  have hz := at_exception hα hT (hs e hey) (he e hey) hpos oth
  rw [u.coefficient hq f hey hpos,v.coefficient hq f hey hpos] at hz
  simp_rw [hr _ (hm hpos)] at hz
  have hg := add_left_cancel (add_right_cancel hz)
  have hval : f a (p%q) ≠ 0 := by
    have heq : p%q = r%q := (hf.at_node e).2
    rw [heq]
    exact ha
  have hfin := Nat.cast_injective (R := F) (mul_right_cancel₀ hval hg)
  change #(w.large.filter fun n => u.tag n = w.loc q r e) =
    #(w.large.filter fun n => v.tag n = w.loc q r e) at hfin
  rw [u.marks.count e hey,v.marks.count e hey] at hfin
  exact hne hfin

end World
end CoprimeSums
