module

public import LambertAlgebraic.Integral
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial Finset
variable {L : Type*} [Field L] [Algebra ℚ L] {x y : L} {d : ℤ}

theorem eval_integral (hx : IsIntegral ℤ x) (p : ℤ[X]) : IsIntegral ℤ (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add];exact hf.add hg
  | monomial n r =>
    rw [aeval_monomial,algebraMap_int_eq]
    exact (isIntegral_intCast _).mul (hx.pow _)

def cleared (x y : L) (d : ℤ) (K : ℕ) : L :=
  ∑ j ∈ range (K+1), aeval x (integralCoeff K j) * ((d:L)*y)^j * (d:L)^(K-j)

theorem cleared_integral (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ ((d:L)*y)) (K : ℕ) :
    IsIntegral ℤ (cleared x y d K) := by
  apply IsIntegral.sum
  intro j _
  exact ((eval_integral hx _).mul (hy.pow j)).mul ((isIntegral_intCast _).pow _)

theorem embedding (σ : L →ₐ[ℚ] ℂ) (x y : L) (d : ℤ) (K : ℕ) :
    σ (cleared x y d K) = (d:ℂ)^K * auxiliary K (σ x) (σ y) := by
  rw [cleared,map_sum,auxiliary,mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have he : σ (aeval x (integralCoeff K j)) = aeval (σ x) (integralCoeff K j) :=
    (aeval_algHom_apply (σ.restrictScalars ℤ) x _).symm
  rw [map_mul,map_mul,map_pow,map_pow,map_mul,map_intCast,he,mul_pow]
  calc
    _ = ((d:ℂ)^j * d^(K-j)) * (aeval (σ x) (integralCoeff K j) * σ y ^ j) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

variable [FiniteDimensional ℚ L]

theorem denominator (y : L) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d:L)*y) := by
  have h : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr
    (IsIntegral.of_finite ℚ y).isAlgebraic
  obtain ⟨d,hd,hi⟩ := h.exists_integral_multiple
  exact ⟨d,hd,by simpa only [zsmul_eq_mul] using hi⟩

theorem norm_lower (hx : IsIntegral ℤ x) (hne : x ≠ 0) :
    1 ≤ ‖∏ σ : L →ₐ[ℚ] ℂ, σ x‖ := by
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  have h : n ≠ 0 := by
    intro he
    rw [he,map_zero] at hn
    exact (Algebra.norm_ne_zero_iff.mpr hne) hn.symm
  rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ x,← hn,← IsScalarTower.algebraMap_apply,
    algebraMap_int_eq,Int.coe_castRingHom,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h

end LambertAlgebraic
