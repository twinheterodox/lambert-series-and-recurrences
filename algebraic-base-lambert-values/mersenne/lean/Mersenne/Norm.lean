module

public import Mersenne.Integral
public import LambertAlgebraic.Norm
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
variable [QZeta3.Mix.Weights]
open Polynomial Finset
variable {L : Type*} [Field L] [Algebra ℚ L] {x y : L} {d : ℤ}

open LambertAlgebraic (eval_integral)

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

end Mersenne
