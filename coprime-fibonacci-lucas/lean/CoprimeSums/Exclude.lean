module

public import CoprimeSums.Integral

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical ComplexConjugate

structure Base {F : Type} [Field F] (σ : F →+* ℂ) (α : F) : Prop where
  integral : IsIntegral ℤ α
  large : 1 < ‖σ α‖
  other : ∀ τ : F →+* ℂ, ‖τ α‖ < 1 ∨ τ = σ ∨ ∀ z, τ z = conj (σ z)

namespace Base

open Tail
variable {F ι : Type} [Field F] {σ : F →+* ℂ} {α : F} (h : Base σ α)
include h

theorem ne : α ≠ 0 := by
  intro he
  have := h.large
  rw [he,map_zero,norm_zero] at this
  norm_num at this

theorem inv : ‖(σ α)⁻¹‖ < 1 := by
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ h.large

variable [NumberField F]
theorem force {b : ℕ → F} {y : F} (hy : Series σ α b y) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ∀ τ : F →+* ℂ,
      (Series τ α b y ∧ ‖(τ α)⁻¹‖ ≤ x) ∨ ‖τ α‖ ≤ x := by
  let r (τ : F →+* ℂ) := if ‖τ α‖ < 1 then ‖τ α‖ else ‖(σ α)⁻¹‖
  obtain ⟨τ,_,ht⟩ := univ.exists_max_image r univ_nonempty
  have hr : 0 < r τ ∧ r τ < 1 := by
    unfold r
    split
    · exact ⟨norm_pos_iff.mpr ((map_ne_zero τ).mpr h.ne),by assumption⟩
    · exact ⟨norm_pos_iff.mpr (inv_ne_zero ((map_ne_zero σ).mpr h.ne)),h.inv⟩
  refine ⟨r τ,hr.1,hr.2,fun ρ => ?_⟩
  have hk := ht ρ (mem_univ _)
  unfold r at hk
  split at hk
  · exact Or.inr hk
  rename_i ha
  left
  rcases (h.other ρ).resolve_left ha with rfl | he
  · exact ⟨hy,hk⟩
  have hcon := (show HasSum _ _ from hy).map Complex.conjCLE Complex.conjCLE.continuous
  constructor
  · unfold Series
    rw [he y]
    refine hcon.congr_fun fun i => ?_
    simp [he]
  · rw [he α,norm_inv,Complex.norm_conj,←norm_inv]
    exact hk

theorem exclude [Fintype ι] {S : Set ℕ} (hi : S.Infinite) (hp : ∀ n ∈ S, 1 < n)
    (hc : S.Pairwise Nat.Coprime) {q : ℕ} (hq : 0 < q) {color : ℕ → ι} {f : ι → ℕ → F}
    (hu : ∀ n ∈ S, ∃ r ∈ Icc 1 q, f (color n) (r%q) ≠ 0)
    {y : F} (hy : Series σ α (digit S q color f) y) : False := by
  obtain ⟨z,hz,hzy,hzf⟩ := Tail.clear f q y
  let g (i : ι) (k : ℕ) := z*f i k
  have he : Series σ α (digit S q color g) (z*y) := by
    unfold Series
    rw [map_mul]
    refine ((show HasSum _ _ from hy).mul_left (σ z)).congr_fun fun k => ?_
    unfold digit g
    rw [←mul_sum,map_mul,mul_assoc]
  obtain ⟨x,hx,h1,hσ⟩ := h.force he
  refine Tail.empty hi hp hc hq h.ne h.integral hzy hzf ?_ hx h1 hσ
  intro n hn
  obtain ⟨r,hr,hr'⟩ := hu n hn
  exact ⟨r,hr,mul_ne_zero hz hr'⟩

end Base
end CoprimeSums
