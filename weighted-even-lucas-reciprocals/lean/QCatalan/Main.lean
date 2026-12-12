module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import QCatalan.Normalization
public import QCatalan.RawCyclotomic
public import QCatalan.DenominatorDescent
public import QCatalan.RawGrowth

@[expose] public section

/- Adapted for Lean 4.36.0 from uplift-universal-inc/q-catalan-irrationality, revision 92b487d. -/

/-! Integrality at all integer bases. -/

open Polynomial Finset
namespace QCatalan
variable {p : ℕ}

/-- Every coefficient of the concrete normalized determinant is an integer. -/
theorem rawPK_coeff_den (hp : 2 ≤ p) (K i : ℕ) :
    ((rawPK p K).coeff i).den = 1 := by
  rw [rawPK, Polynomial.coeff_mul_C]
  apply normalized_coefficient_den hp K i (rawCK p K)
  apply Generic.denominators_clear_of_cyclotomic_bounds (𝕜 := ℂ) hp K i
  intro d hd ω hω
  exact Generic.raw_cyclotomic_coeff_bound hω (mem_Icc.mp hd).1 K i

end QCatalan
