module

public import Mersenne.Expansion
public import Mersenne.Moments
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.Integral

@[expose] public section
noncomputable section
namespace Mersenne
open IntermediateField Polynomial QZeta3.Mix
open scoped nonZeroDivisors
variable {z y : ℂ}

theorem represent (ha : IsAlgebraic ℚ z) (hy : y ∈ ℚ⟮z⟯) :
    ∃ (g : ℤ[X]) (h : ℤ), h ≠ 0 ∧ aeval z g = (h:ℂ)*y := by
  change y ∈ ℚ⟮z⟯.toSubalgebra at hy
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ha, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p,hp⟩ := hy
  let R := nonZeroDivisors ℤ
  obtain ⟨a,ha',he⟩ := IsLocalization.integerNormalization_spec R p
  refine ⟨IsLocalization.integerNormalization R p,a,mem_nonZeroDivisors_iff_ne_zero.mp ha',?_⟩
  change aeval z p = y at hp
  rw [← aeval_map_algebraMap ℚ z,he,AlgHom.map_smul_of_tower,hp,zsmul_eq_mul]

theorem common_scale (hi : IsIntegral ℤ z) {A B C : ℂ}
    (hA : A ∈ ℚ⟮z⟯) (hB : B ∈ ℚ⟮z⟯) (hC : C ∈ ℚ⟮z⟯) :
    ∃ (u v w : ℤ[X]) (d : ℤ), d ≠ 0 ∧
      aeval z u = (d:ℂ)*(2*A-2*B+2*C) ∧
      aeval z v = (d:ℂ)*(2*B-3*C) ∧ aeval z w = (d:ℂ)*C := by
  have ha := (show IsIntegral ℚ z from hi.tower_top).isAlgebraic
  obtain ⟨u,a,ha',hu⟩ := represent ha hA
  obtain ⟨v,b,hb',hv⟩ := represent ha hB
  obtain ⟨w,c,hc',hw⟩ := represent ha hC
  let P := Polynomial.C (b*c) * u
  let Q := Polynomial.C (a*c) * v
  let R := Polynomial.C (a*b) * w
  refine ⟨2*P-2*Q+2*R,2*Q-3*R,R,a*b*c,mul_ne_zero (mul_ne_zero ha' hb') hc',?_⟩
  simp only [P,Q,R,map_add,map_sub,map_mul,map_ofNat,aeval_C,algebraMap_int_eq,
    hu,hv,hw,Int.cast_mul,show ∀ t : ℤ, Int.castRingHom ℂ t = (t:ℂ) from fun _ ↦ rfl]
  constructor
  · ring
  constructor <;> ring

end Mersenne
