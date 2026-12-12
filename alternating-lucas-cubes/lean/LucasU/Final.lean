module

/- Adapted from LucasU at daf7bd64b7b9c08c35d9e65e00d221a439770797.
   The analytic ingredients now allow either sign of the small unit.
   See LICENSE and NOTICE. -/
public import LucasU.Main
public import LucasU.Stride
public import LucasU.Analytic.All
public import LucasU.NonVan.Nonvanishing
public import LucasU.Conj.ConjBound
public import LucasU.Cost.CostBound
public import LucasU.Denom.Integrality

@[expose] public section
namespace LucasU

theorem irrational_alternating {a : ℕ} {E : ℤ} (hA : Admissible a E) :
    Irrational (alternating a E) :=
  Irrational.of_neg (irrational_negative_of hA (Analytic.decayBound (good_negative hA))
    (Conj.conjBound (good_negative hA)) (Denom.integrality (good_negative hA).1)
    (Cost.costBound (good_negative hA)) (NonVan.nonvanishing (good_negative hA)))

theorem irrational_stride {a k : ℕ} {E : ℤ} (hA : Admissible a E) (hk : 1 ≤ k) :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (Useq a E (k*(n+1)) : ℝ)^3) := by
  have h := (irrational_alternating (stride_admissible hA hk)).div_intCast
    (pow_ne_zero 3 (stride_nonzero hA hk))
  unfold alternating at h
  rw [Int.cast_pow,← tsum_div_const] at h
  convert h using 1
  apply tsum_congr
  intro n
  rw [stride_formula hA hk,Int.cast_mul,mul_pow,mul_comm ((Useq a E k:ℝ)^3),div_div]

end LucasU
