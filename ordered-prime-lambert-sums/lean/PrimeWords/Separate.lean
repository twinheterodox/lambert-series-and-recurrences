module

public import PrimeWords.Guards

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {f : ℕ → ℤ} {R C x y N D : ℕ}

theorem Beyond.mul (h : Beyond N x) (g : Beyond N y) : Beyond N (x*y) := by
  refine ⟨Nat.mul_pos h.1 g.1,fun p hp => ?_⟩
  rw [Nat.primeFactors_mul h.1.ne' g.1.ne',mem_union] at hp
  exact hp.elim (h.2 p) (g.2 p)

theorem Beyond.weaken (h : Beyond N x) (le : D ≤ N) : Beyond D x :=
  ⟨h.1,fun p hp => le.trans_lt (h.2 p hp)⟩

theorem Beyond.disjoint (h : Beyond N y) (hx : 0 < x) (le : x ≤ N) :
    x.Coprime y := by
  apply Nat.coprime_of_dvd'
  intro p pr hp hq
  exact ((h.2 p (Nat.mem_primeFactors.mpr ⟨pr,hq,h.1.ne'⟩)).not_ge
    ((Nat.le_of_dvd hx hp).trans le)).elim

theorem Sparse.at_one (h : Sparse f R C) : f 1 = 0 := by
  by_contra he
  exact lt_irrefl _ (h.composite _ he).1

theorem Sparse.unit (h : Sparse f R C) : contribution f 1 = 0 := by
  simp [contribution,h.at_one]

theorem Sparse.prime (h : Sparse f R C) {p : ℕ} (pr : p.Prime) :
    contribution f p = 0 := by
  apply sum_eq_zero
  intro e he
  rcases (Nat.dvd_prime pr).mp (Nat.mem_divisors.mp he).1 with rfl|rfl
  · exact h.at_one
  by_contra hn
  exact (h.composite _ hn).2 pr

theorem Sparse.separate (h : Sparse f R C) (hx : 0 < x)
    (hd : x ≤ D) (g : Protect f x D) (hy : Beyond D y) :
    contribution f (x*y) = contribution f x + contribution f y := by
  let V (n : ℕ) := n.divisors.filter fun e => f e ≠ 0
  have eq (n) : contribution f n = ∑ e ∈ V n, f e :=
    (sum_filter_of_ne fun _ _ he => he).symm
  have hu : V (x*y) = V x ∪ V y := by
    ext e
    simp only [V,mem_filter,Nat.mem_divisors,mem_union,ne_eq,mul_ne_zero hx.ne' hy.1.ne',
      hx.ne',hy.1.ne',not_false_eq_true,and_true]
    constructor
    · rintro ⟨he,hh⟩
      by_cases hc : e.Coprime x
      · exact Or.inr ⟨hc.dvd_of_dvd_mul_left he,hh⟩
      left
      have hend := (h.composite _ hh).1
      have hl : e ≤ D := by
        by_contra hu
        apply hc
        apply Nat.coprime_of_dvd'
        intro p hp hp₁ hp₂
        exact (hu (g e hh p (Nat.mem_primeFactors.mpr ⟨hp,hp₁,by omega⟩)
          (Nat.le_of_dvd hx hp₂))).elim
      exact ⟨(hy.disjoint (by omega : 0 < e) hl).dvd_of_dvd_mul_right he,hh⟩
    · rintro (⟨he,hh⟩|⟨he,hh⟩)
      · exact ⟨dvd_mul_of_dvd_left he _,hh⟩
      · exact ⟨dvd_mul_of_dvd_right he _,hh⟩
  have dj : Disjoint (V x) (V y) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have hh := (h.composite _ (mem_filter.mp he).2).1
    have hd' := Nat.dvd_gcd (Nat.mem_divisors.mp (mem_filter.mp he).1).1
      (Nat.mem_divisors.mp (mem_filter.mp he').1).1
    rw [(hy.disjoint hx hd).gcd_eq_one] at hd'
    exact hh.not_ge (Nat.le_of_dvd (by decide) hd')
  rw [eq,eq x,eq y,hu,sum_union dj]

theorem Sparse.spell {α : Type} {χ : ℕ → Option α} (hf : Sparse f R C)
    (rich : Rich χ) (N : ℕ) (v : List α) :
    ∃ P, Beyond N P ∧ #P.primeFactors ≤ v.length ∧ word χ P.primeFactors = v ∧
      contribution f P = 0 := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨1,by simp [Beyond,word,hf.unit]⟩
  | append_singleton u a ih =>
    obtain ⟨P,hP,hc,hw,hf'⟩ := ih
    obtain ⟨D,hd,hh⟩ := hf.bound P
    obtain ⟨g,_,hg⟩ := rich.batch Unit (D+N) a
    let p := g ()
    obtain ⟨hl,pr,hχ⟩ := hg ()
    have hp : Beyond (D+N) p := by
      refine ⟨pr.pos,?_⟩
      simpa [show p = g () by rfl,pr.primeFactors] using hl
    have hb : Before P.primeFactors {p} := by
      intro i hi j hj
      rw [mem_singleton] at hj
      have hu := Nat.le_of_dvd hP.1 (Nat.mem_primeFactors.mp hi).2.1
      unfold p at hj
      omega
    have ep : (P*p).primeFactors = P.primeFactors ∪ {p} := by
      rw [Nat.primeFactors_mul hP.1.ne' pr.ne_zero,show p = g () by rfl,pr.primeFactors]
    refine ⟨P*p,hP.mul (hp.weaken (by omega)),?_,?_,?_⟩
    · rw [ep,List.length_append,List.length_singleton]
      exact (card_union_le _ _).trans (by rw [card_singleton];omega)
    · rw [ep,word_join χ hb,hw]
      simp [word,p,hχ]
    · rw [hf.separate hP.1 hd hh (hp.weaken (by omega)),hf',hf.prime pr,zero_add]

end PrimeWords
