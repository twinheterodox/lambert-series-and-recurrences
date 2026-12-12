module

public import Mixed.IntegerFractions
public import Mixed.LocalPoleDescent
public import Mixed.GenericEvaluation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/- Adapted to polynomial weights for Lean 4.36.0 from uplift-universal-inc/qzeta_3-irrationality, revision d12d56f. -/

/-! # From local cyclotomic pole bounds to integer Laurent coefficients

The only input in this module is the local pole estimate. The descent itself uses
monic integer denominators and checks every nonzero point, including points that
are not roots of unity.
-/

open Polynomial Finset

namespace QZeta3.Mix

-- The local weights vary with the hypothetical relation.
set_option linter.concreteInstances false

variable [Weights]

/-- The polynomial whose natural-base evaluation is the multiplier `CK`. -/
noncomputable def cyclotomicClearing (K : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 K, (cyclotomic d ℤ) ^ cApp K d

theorem cyclotomicClearing_monic (K : ℕ) : (cyclotomicClearing K).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _

@[simp] theorem cyclotomicClearing_eval (p K : ℕ) :
    (cyclotomicClearing K).eval (p : ℤ) = CK p K := by
  simp [cyclotomicClearing, CK, Phi, Polynomial.eval_prod]

variable {𝕜 : Type*} [Field 𝕜]

theorem cyclotomicClearing_map (K : ℕ) :
    (cyclotomicClearing K).map (Int.castRingHom 𝕜) =
      ∏ d ∈ Icc 1 K, (cyclotomic d 𝕜) ^ cApp K d := by
  simp [cyclotomicClearing, Polynomial.map_prod, Polynomial.map_cyclotomic]

/-- The chosen factor provides at least the requested local multiplicity. -/
theorem uniformizer_pow_dvd_cyclotomicClearing (K d : ℕ) (hd : d ∈ Icc 1 K)
    (ω : 𝕜) (hω : IsPrimitiveRoot ω d) :
    (X - C ω) ^ cApp K d ∣ (cyclotomicClearing K).map (Int.castRingHom 𝕜) := by
  rw [cyclotomicClearing_map]
  exact (pow_dvd_pow_of_dvd
    (Polynomial.dvd_iff_isRoot.mpr (hω.isRoot_cyclotomic (mem_Icc.mp hd).1)) _).trans
    (Finset.dvd_prod_of_mem (fun e => (cyclotomic e 𝕜) ^ cApp K e) hd)

/-- Away from zero and geometric roots, every determinant coefficient is regular. -/
theorem Delta_coeff_regular_of_not_root (K i : ℕ) (ω : 𝕜) (hω : ω ≠ 0)
    (hgeom : ∀ n ∈ Icc 1 K, ω ^ n ≠ 1) :
    (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i ∈ regularAt ω := by
  apply LocalizationData.Delta_coeff_mem (R := regularAt ω)
  exact ⟨base_mem_regularAt ω, inv_base_mem_regularAt ω hω,
    fun n hn => inv_geometric_mem_regularAt ω n (hgeom n hn)⟩

/-- Local bounds at primitive roots suffice to clear every nonzero finite pole. -/
theorem cyclotomicClearing_mul_regular (K i : ℕ)
    (hbound : ∀ d ∈ Icc 1 K, ∀ ω : 𝕜, IsPrimitiveRoot ω d →
      uniformizer ω ^ cApp K d * (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i ∈ regularAt ω)
    (ω : 𝕜) (hω : ω ≠ 0) :
    intPolynomialMap (𝕜 := 𝕜) (cyclotomicClearing K) *
      (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i ∈ regularAt ω := by
  classical
  by_cases hroot : ∃ n ∈ Icc 1 K, ω ^ n = 1
  · obtain ⟨n, hn, hpow⟩ := hroot
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hdpos : 0 < orderOf ω := Nat.pos_of_dvd_of_pos hdvd (mem_Icc.mp hn).1
    have hd : orderOf ω ∈ Icc 1 K :=
      mem_Icc.mpr ⟨hdpos, (Nat.le_of_dvd (mem_Icc.mp hn).1 hdvd).trans (mem_Icc.mp hn).2⟩
    obtain ⟨A, hA⟩ := uniformizer_pow_dvd_cyclotomicClearing K (orderOf ω) hd ω
      (IsPrimitiveRoot.orderOf ω)
    have hr := (regularAt ω).mul_mem (polynomial_mem_regularAt ω A)
      (hbound (orderOf ω) hd ω (IsPrimitiveRoot.orderOf ω))
    convert hr using 1
    rw [intPolynomialMap_apply, hA, map_mul, map_pow]
    simp only [uniformizer]
    ring
  · exact (regularAt ω).mul_mem (polynomial_mem_regularAt ω _)
      (Delta_coeff_regular_of_not_root K i ω hω (by simpa using hroot))

variable [CharZero 𝕜]

/-- Global Gauss descent: multiplying by the cyclotomic factor leaves only an integer
Laurent polynomial, with no numerical specializations or unproved integrality assumptions. -/
theorem exists_integer_laurent_of_cyclotomic_bounds [IsAlgClosed 𝕜] (K i : ℕ)
    (hbound : ∀ d ∈ Icc 1 K, ∀ ω : 𝕜, IsPrimitiveRoot ω d →
      uniformizer ω ^ cApp K d * (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i ∈ regularAt ω) :
    ∃ m : ℕ, ∃ A : ℤ[X],
      intPolynomialMap (𝕜 := 𝕜) (X ^ m) *
        (intPolynomialMap (cyclotomicClearing K) *
          (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i) = intPolynomialMap A := by
  let x := intPolynomialMap (𝕜 := 𝕜) (cyclotomicClearing K) *
    (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i
  have hx : x ∈ integerMonicFractions := integerMonicFractions.mul_mem
    (integerPolynomial_mem _) (Delta_coeff_integerMonicFraction K i)
  obtain ⟨m, P, hP⟩ := exists_polynomial_multiple_of_regular_uniformizers x 1
    (fun ω hω => by
      have hmult : rootMultiplicity ω (1 : 𝕜[X]) = 0 := by
        simpa only [map_one] using rootMultiplicity_C (1 : 𝕜) ω
      simpa only [hmult, pow_zero, one_mul] using
        cyclotomicClearing_mul_regular K i hbound ω hω)
  have hP' : intPolynomialMap (𝕜 := 𝕜) (X ^ m) * x =
      algebraMap 𝕜[X] (RatFunc 𝕜) P := by
    simpa [intPolynomialMap] using hP
  obtain ⟨A, hA⟩ := laurent_of_integerMonicFraction x hx m P hP'
  exact ⟨m, A, hA⟩

end QZeta3.Mix
