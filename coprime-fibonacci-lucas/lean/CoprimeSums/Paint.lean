module

public import CoprimeSums.Offsets
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
open scoped Classical
variable {w : World} {q r R : ℕ} {ι : Type} {color : ℕ → ι} {a : ι}

structure Painted (w : World) (q r : ℕ) (color : ℕ → ι) (a : ι)
    (x tag : ℕ → ℕ) : Prop where
  lim : ∀ n ∈ w.large, tag n ≤ 4*w.H^3
  row : ∀ p < 4*w.H^3, ∀ n ∈ w.large, tag n = p →
    color n = a ∧ ∃ e ∈ w.rows q, w.loc q r e = p
  count : ∀ e ∈ w.rows q, #(w.large.filter fun n => tag n = w.loc q r e) = x e

theorem Fit.paint (h : w.Fit q r) (x : ℕ → ℕ)
    (hp : ∑ d ∈ w.rows q, x d ≤ #(w.large.filter fun n => color n = a)) :
    ∃ tag, w.Painted q r color a x tag := by
  let S := w.rows q
  let T := w.large.filter fun n => color n = a
  let J := (d : ↥S) × Fin (x d.val)
  have hc : Fintype.card J ≤ Fintype.card ↥T := by
    unfold J
    simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,sum_coe_sort]
    exact hp
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let g := fun i : J => (f i).val
  have hg : Function.Injective g := fun i j he => f.injective (Subtype.ext he)
  have ht (i : J) : g i ∈ w.large ∧ color (g i) = a := mem_filter.mp (f i).property
  let tag := fun n => if e : ∃ i, g i = n then w.loc q r e.choose.1.val else 4*w.H^3
  have hm (i : J) : tag (g i) = w.loc q r i.1.val := by
    have hi : ∃ j, g j = g i := ⟨i,rfl⟩
    unfold tag
    rw [dite_eq_left hi, hg hi.choose_spec]
  have hu : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
  have hp' := w.hh
  refine ⟨tag,?_,?_,?_⟩
  · intro n _
    unfold tag
    split
    · rename_i e
      have := (h.place e.choose.1.property).2.1
      omega
    exact le_rfl
  · intro p hp n _ he
    unfold tag at he
    split at he
    · rename_i e
      exact ⟨e.choose_spec ▸ (ht e.choose).2,_,e.choose.1.property,he⟩
    omega
  intro e he
  let l := fun j : Fin (x e) => g ⟨⟨e,he⟩,j⟩
  have hl : Function.Injective l := by
    intro u v huv
    have eq := hg huv
    exact Fin.ext (congrArg (fun i : J => i.2.val) eq)
  have hE : w.large.filter (fun n => tag n = w.loc q r e) = univ.image l := by
    ext n
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hn⟩
      have hy : ∃ i, g i = n := by
        by_contra! hf
        have hh := (h.place he).2.1
        have hz : tag n = 4*w.H^3 := by simp [tag,hf]
        omega
      obtain ⟨⟨⟨d,hd⟩,j⟩,rfl⟩ := hy
      rw [hm] at hn
      have heq : d = e := h.one hd he hn
      subst d
      exact ⟨j,mem_univ _,rfl⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨(ht _).1,hm _⟩
  rw [hE,card_image_of_injective _ hl,card_univ,Fintype.card_fin]

def capacity (w : World) (q R d : ℕ) := 2^(w.H/(margin q*R*d))

theorem Painted.spread {x tag : ℕ → ℕ} (ht : w.Painted q r color a x tag) (h : w.Fit q r)
    (hr : 0 < R) (hx : ∀ d ∈ w.rows q, x d < w.capacity q R d) :
    w.spaced (avoidFactor q) (margin q) R tag := by
  rintro p hp ⟨n,hn,he⟩
  obtain ⟨_,e,hey,rfl⟩ := ht.row p hp n hn he
  obtain ⟨_,hl,hu⟩ := h.place hey
  refine ⟨hu,hl,?_⟩
  intro d hd hc hdv
  have hd' : d ∈ w.rows q := mem_filter.mpr ⟨hd,hc⟩
  have hh := Nat.le_of_dvd (mem_Icc.mp (row_range hey)).1 ((h.separate hd' e).mp hdv)
  rw [ht.count e hey]
  refine (hx e hey).le.trans (Nat.pow_le_pow_right (by decide) ?_)
  have := (mem_Icc.mp hd).1
  exact Nat.div_le_div_left (Nat.mul_le_mul_left _ hh) (by unfold margin; positivity)

end World
end CoprimeSums
