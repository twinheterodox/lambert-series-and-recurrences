module

public import CoprimeSums.General
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open IntermediateField
open scoped ComplexConjugate

theorem at_generator {E : Type} [Field E] [CharZero E] {x : E}
    {σ τ : ℚ⟮x⟯ →+* ℂ} (h : σ (AdjoinSimple.gen ℚ x) = τ (AdjoinSimple.gen ℚ x)) :
    σ = τ := by
  have he : σ.toRatAlgHom = τ.toRatAlgHom := by
    apply adjoin_algHom_ext
    intro y hy
    obtain rfl : y = x := hy
    exact h
  exact congrArg AlgHom.toRingHom he

def pisot (x : ℂ) : Prop :=
  IsIntegral ℤ x ∧ 1 < ‖x‖ ∧ ∀ τ : ℚ⟮x⟯ →+* ℂ,
    ‖τ (AdjoinSimple.gen ℚ x)‖ < 1 ∨ τ (AdjoinSimple.gen ℚ x) = x ∨
      τ (AdjoinSimple.gen ℚ x) = conj x

theorem generated {x : ℂ} (h : pisot x) :
    Base ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) := by
  let σ := ℚ⟮x⟯.val.toRingHom
  refine ⟨(isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp h.1,h.2.1,fun τ => ?_⟩
  rcases h.2.2 τ with ha | he | he
  · exact .inl ha
  · exact .inr (.inl (at_generator he))
  · have ht : τ = (starRingEnd ℂ).comp σ := at_generator he
    exact .inr (.inr (fun z => DFunLike.congr_fun ht z))

theorem fieldCriterion {x : ℂ} (h : pisot x) {q : ℕ} (hq : 0 < q)
    {c : ℕ → ℕ → ℚ⟮x⟯} (hc : (Set.range c).Finite) {S : Set ℕ}
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) :
    Summable (lambert ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) S q c) ∧
      ((∑' n, lambert ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) S q c n) ∈ ℚ⟮x⟯ ↔
        (used S q c).Finite) := by
  let := adjoin.finiteDimensional (show IsIntegral ℚ x from h.1.tower_top)
  let : NumberField ℚ⟮x⟯ := NumberField.mk
  have he : Set.range ℚ⟮x⟯.val.toRingHom = (ℚ⟮x⟯ : Set ℂ) := by
    ext z
    exact ⟨by rintro ⟨v,rfl⟩; exact v.property,fun hz => ⟨⟨z,hz⟩,rfl⟩⟩
  have hh := periodic (generated h) hq hc hp hs
  rw [he] at hh
  exact ⟨hh.1,Iff.trans SetLike.mem_coe.symm hh.2⟩
end CoprimeSums
