module

public import Mersenne.Growth
public import LambertAlgebraic.Conjugates
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
variable [QZeta3.Mix.Weights]
open IntermediateField AdjoinSimple
open scoped ComplexConjugate
variable {z : ℂ}

open LambertAlgebraic (Growth emb_ext emb_conj)
open QZeta3.Mix Polynomial

theorem conj_Z (z : ℂ) : Z (conj z) = conj (Z z) := by
  have hm (p : ℤ[X]) : conj (aeval z p) = aeval (conj z) p :=
    (aeval_algHom_apply ((starRingEnd ℂ).toRatAlgHom.restrictScalars ℤ) z p).symm
  rw [Z,Z,Complex.conj_tsum]
  refine tsum_congr fun i ↦ ?_
  by_cases hi : i = 0
  · simp [hi,mu]
  simp [mu,hi,quadratic,hm]

theorem all_emb (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → w ≠ conj z → ‖w‖ ≤ 1)
    (y : ℚ⟮z⟯) (hy : ℚ⟮z⟯.val y = Z z) (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) {r : ℝ} (hr : 1 < r) :
    Growth (fun K ↦ auxiliary K (σ (gen ℚ z)) (σ y)) ((52/100-5/12+3)*Real.log r) := by
  have hp : 0 < (52/100-5/12+3)*Real.log r := mul_pos (by norm_num) (Real.log_pos hr)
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

end Mersenne
