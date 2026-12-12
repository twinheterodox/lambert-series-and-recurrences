module

public import Mersenne.Descent
public import LambertAlgebraic.Specialize

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3.Mix QZeta3.Mix.Specialization Polynomial
open LambertAlgebraic (norm_base no_root)
set_option linter.concreteInstances false
variable [Weights] {z : ℂ}

local notation "t" => (RatFunc.X : RatFunc ℂ)

theorem localization (hz : 1 < ‖z‖) (K : ℕ) :
    LocalizationData (regularAt z) t K :=
  ⟨base_mem_regularAt _,inv_base_mem_regularAt _ (norm_base hz),
   fun n hn ↦ inv_geometric_mem_regularAt _ n (no_root hz (Finset.mem_Icc.mp hn).1)⟩

theorem map_int (z : ℂ) (A : ℤ[X]) :
    Maps (localEval z) (intPolynomialMap A) (aeval z A) := by
  refine ⟨⟨_,polynomial_mem_regularAt z (A.map (Int.castRingHom ℂ))⟩,rfl,?_⟩
  rw [localEval_polynomial]
  simp [eval_map,aeval_def]

def multiplier (K : ℕ) (z : ℂ) := scale K z * aeval z (cyclotomicClearing K)

def integralCoeff (K i : ℕ) := (integral K i).choose

theorem coefficient (K i : ℕ) (hz : 1 < ‖z‖) :
    aeval z (integralCoeff K i) = multiplier K z * (Delta z K).coeff i := by
  let h := localization hz K
  have ht : Maps (localEval z) t z :=
    ⟨⟨t,h.base_mem⟩,rfl,by rw [localEval_apply];simp⟩
  have hi : (t^QZeta3.AK K)⁻¹ ∈ regularAt z := by
    rw [← inv_pow];exact (regularAt z).pow_mem h.inv_base_mem _
  have hh : Maps (localEval z) (rationalCoeff K i) (multiplier K z * (Delta z K).coeff i) := by
    rw [multiplier,mul_assoc]
    exact ((ht.pow _).mul (((ht.pow _).inv hi).pow _)).mul
      ((map_int z _).mul ((maps_Delta h ht).coeff i))
  have he : rationalCoeff K i = intPolynomialMap (integralCoeff K i) := (integral K i).choose_spec
  rw [he] at hh
  have ha : intPolynomialMap (𝕜 := ℂ) (integralCoeff K i) ∈ regularAt z :=
    polynomial_mem_regularAt _ _
  exact ((map_int z _).value ha).symm.trans (hh.value ha)

def auxiliary (K : ℕ) (z y : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (K+1), aeval z (integralCoeff K j) * y^j

theorem auxiliary_eq (K : ℕ) (hz : 1 < ‖z‖) (y : ℂ) :
    auxiliary K z y = multiplier K z * (Delta z K).eval y := by
  have hd : (Delta z K).natDegree ≤ K := by
    unfold Delta
    simpa using Polynomial.natDegree_det_X_add_C_le (hankelLin z K) (hankelConst z K)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coefficient K i hz,mul_assoc]

end Mersenne
