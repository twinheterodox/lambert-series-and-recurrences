module

public import LambertAlgebraic.Growth
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open IntermediateField AdjoinSimple
open scoped ComplexConjugate
variable {z : ℂ}

theorem conj_Z (z : ℂ) : Z (conj z) = conj (Z z) := by
  rw [Z,Z,Complex.conj_tsum]
  exact tsum_congr fun i ↦ by simp

theorem emb_ext (σ τ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) (h : σ (gen ℚ z) = τ (gen ℚ z)) :
    σ = τ := by
  apply adjoin_algHom_ext ℚ
  intro x hx
  obtain rfl : x = z := hx
  exact h

theorem emb_conj (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) : IsConjRoot ℚ z (σ (gen ℚ z)) := by
  change minpoly ℚ (ℚ⟮z⟯.val (gen ℚ z)) = minpoly ℚ (σ (gen ℚ z))
  rw [minpoly.algHom_eq _ ℚ⟮z⟯.val.injective,minpoly.algHom_eq _ σ.injective]

theorem all_emb (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → w ≠ conj z → ‖w‖ ≤ 1)
    (y : ℚ⟮z⟯) (hy : ℚ⟮z⟯.val y = Z z) (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) {r : ℝ} (hr : 1 < r) :
    Growth (fun K ↦ auxiliary K (σ (gen ℚ z)) (σ y)) ((107/192-1/2+3)*Real.log r) := by
  have hp : 0 < (107/192-1/2+3)*Real.log r := mul_pos (by norm_num) (Real.log_pos hr)
  by_cases h : σ (gen ℚ z) = z
  · have hs := emb_ext σ ℚ⟮z⟯.val h
    have he : σ y = Z z := hs.symm ▸ hy
    simp only [h,he]
    exact (small hz).weaken ((gain_neg hz).le.trans hp.le)
  by_cases h' : σ (gen ℚ z) = conj z
  · let τ := (starRingEnd ℂ).toRatAlgHom.comp ℚ⟮z⟯.val
    have hs := emb_ext σ τ h'
    have he : σ y = Z (conj z) := by
      rw [hs,conj_Z,← hy];rfl
    have hz' : 1 < ‖conj z‖ := by simpa using hz
    simp only [h',he]
    exact (small hz').weaken ((gain_neg hz').le.trans hp.le)
  exact disk_bound hr (hc _ (emb_conj σ) h h') (σ y)

end LambertAlgebraic
