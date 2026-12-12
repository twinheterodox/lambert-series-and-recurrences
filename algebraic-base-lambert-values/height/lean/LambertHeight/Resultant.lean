module

public import LambertHeight.Polynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset IntermediateField
open scoped ComplexConjugate
variable {f q : ℤ[X]} {z y : ℂ}

def conjugates (f : ℤ[X]) := (f.map (algebraMap ℤ ℂ)).roots.toFinset

def measure (f : ℤ[X]) := ‖(f.leadingCoeff:ℂ)‖ * ∏ w ∈ conjugates f, max 1 ‖w‖

def places (z : ℂ) : ℕ := if z.im = 0 then 1 else 2

theorem conj_eval (f : ℤ[X]) (z : ℂ) : aeval (conj z) f = conj (aeval z f) :=
  aeval_algHom_apply (Complex.conjAe.restrictScalars ℤ) z f

theorem nonzero (hf : Irreducible (f.map (algebraMap ℤ ℚ))) : f ≠ 0 := by
  intro h; exact hf.ne_zero (by simp [h])

theorem root_iff (hf : Irreducible (f.map (algebraMap ℤ ℚ))) :
    z ∈ conjugates f ↔ aeval z f = 0 := by
  rw [conjugates,Multiset.mem_toFinset,mem_roots ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr (nonzero hf)),IsRoot,eval_map_algebraMap]

theorem representation (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hz : aeval z f = 0)
    (hy : y ∈ ℚ⟮z⟯) : ∃ (g : ℤ[X]) (h : ℤ), h ≠ 0 ∧ y = aeval z g / h := by
  have ha : IsAlgebraic ℚ z := ⟨_,hf.ne_zero,by rwa [aeval_map_algebraMap]⟩
  change y ∈ ℚ⟮z⟯.toSubalgebra at hy
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ha, Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p,hp⟩ := hy
  let M := nonZeroDivisors ℤ
  obtain ⟨a,ha',he⟩ := IsLocalization.integerNormalization_spec M p
  have h : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha'
  refine ⟨IsLocalization.integerNormalization M p,a,h,?_⟩
  have H : aeval z (IsLocalization.integerNormalization M p) = a • aeval z p := by
    rw [← aeval_map_algebraMap ℚ z,he,AlgHom.map_smul_of_tower]
  change aeval z p = y at hp
  rw [H,hp,zsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast h : (a:ℂ) ≠ 0)]

theorem common_root (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hz : aeval z f = 0)
    (hq : aeval z q ≠ 0) (w : ℂ) (hw : w ∈ conjugates f) : aeval w q ≠ 0 := by
  have hw' : aeval w (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap];exact (root_iff hf).mp hw
  have hd : aeval z (minpoly ℚ w) = 0 := by
    rw [← minpoly.eq_of_irreducible hf hw',map_mul,aeval_map_algebraMap,hz,zero_mul]
  intro h
  have h' : aeval w (q.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
  exact hq ((aeval_map_algebraMap ℚ z q).symm.trans
    (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ w h') hd))

theorem integral_product (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hz : aeval z f = 0)
    (hq : aeval z q ≠ 0) {n : ℕ} (hd : q.natDegree ≤ n) :
    1 ≤ ‖(f.leadingCoeff:ℂ)^n * ∏ w ∈ conjugates f, aeval w q‖ := by
  let F := f.map (algebraMap ℤ ℂ)
  have hnodup : F.roots.Nodup := by
    have hs : F.Separable := by
      have he : ((f.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)).Separable := hf.separable.map
      rwa [Polynomial.map_map,← IsScalarTower.algebraMap_eq] at he
    exact nodup_roots hs
  have he : (conjugates f).val = F.roots := Multiset.dedup_eq_self.mpr hnodup
  have h : (f.leadingCoeff:ℂ)^n * ∏ w ∈ conjugates f, aeval w q =
      ((resultant f q f.natDegree n : ℤ):ℂ) := by
    have hm := resultant_eq_prod_eval F (q.map (algebraMap ℤ ℂ)) n (natDegree_map_le.trans hd)
      (IsAlgClosed.splits _)
    have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
    rw [show F.natDegree = f.natDegree from natDegree_map_eq_of_injective hi f,
      show F.leadingCoeff = (f.leadingCoeff:ℂ) from leadingCoeff_map_of_injective hi f] at hm
    unfold F at hm
    rw [resultant_map_map] at hm
    rw [prod_eq_multiset_prod,he]
    rw [show (fun w : ℂ ↦ aeval w q) = (fun w ↦ (q.map (algebraMap ℤ ℂ)).eval w) by
      funext w;rw [eval_map_algebraMap]]
    exact hm.symm
  have hl : (f.leadingCoeff:ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr (nonzero hf)
  have hne := mul_ne_zero (pow_ne_zero n hl) (prod_ne_zero_iff.mpr (common_root hf hz hq))
  rw [h] at hne ⊢
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (show resultant f q f.natDegree n ≠ 0 by exact_mod_cast hne)

end LambertHeight
