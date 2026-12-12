module

public import Mersenne.Extraction
public import Mixed.CyclotomicPoleBounds
public import Mixed.DenominatorDescent

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3.Mix Polynomial
set_option linter.concreteInstances false
variable [Weights]

local notation "t" => (RatFunc.X : RatFunc ℂ)

def rationalCoeff (K i : ℕ) : RatFunc ℂ :=
  t^(loss K) * (t^(QZeta3.AK K))⁻¹^K *
    (intPolynomialMap (cyclotomicClearing K) * (Delta t K).coeff i)

theorem regular_everywhere (K i : ℕ) (z : ℂ) : rationalCoeff K i ∈ regularAt z := by
  unfold rationalCoeff
  by_cases hz : z = 0
  · subst z
    rw [mul_left_comm]
    exact (regularAt 0).mul_mem (polynomial_mem_regularAt _ _) (determinant_regular K i)
  apply (regularAt z).mul_mem _ (cyclotomicClearing_mul_regular K i
    (cyclotomic_Delta_coeff_bound K i) z hz)
  rw [← inv_pow t]
  exact (regularAt z).mul_mem ((regularAt z).pow_mem (base_mem_regularAt _) _)
    ((regularAt z).pow_mem ((regularAt z).pow_mem (inv_base_mem_regularAt z hz) _) _)

theorem integral (K i : ℕ) :
    ∃ A : ℤ[X], rationalCoeff K i = intPolynomialMap A := by
  let x := rationalCoeff K i
  have hd : x.denom ∣ (1 : ℂ[X]) := by
    apply (IsAlgClosed.splits x.denom).dvd_of_roots_le_roots (RatFunc.denom_ne_zero x)
    apply Multiset.le_iff_count.mpr
    intro z
    simp only [Polynomial.count_roots]
    have he := denom_rootMultiplicity_le_of_regular z x 0
      (by rw [pow_zero,one_mul];exact regular_everywhere K i z)
    exact he.trans (Nat.zero_le _)
  obtain ⟨P,hP⟩ := exists_polynomial_multiple_of_denom_dvd x 1 hd
  rw [map_one,one_mul] at hP
  refine polynomial_of_integerMonicFraction _ ?_ P hP
  let R := integerMonicFractions (𝕜 := ℂ)
  have hx : t ∈ R := (integerMonicFraction_localization 1).base_mem
  have hi : t⁻¹ ∈ R := (integerMonicFraction_localization 1).inv_base_mem
  unfold rationalCoeff
  rw [← inv_pow t]
  exact R.mul_mem (R.mul_mem (R.pow_mem hx _) (R.pow_mem (R.pow_mem hi _) _))
    (R.mul_mem (integerPolynomial_mem _) (Delta_coeff_integerMonicFraction K i))

end Mersenne
