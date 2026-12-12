module

public import LambertAlgebraic.Theorem

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial IntermediateField
open scoped ComplexConjugate

theorem golden_eq : (golden:ℂ)^2 = golden + 1 := by
  have h : golden^2 = golden+1 := by
    unfold golden
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  exact_mod_cast h

theorem golden_hi : 1 < ‖(golden:ℂ)‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold golden
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),Real.sqrt_nonneg 5]

theorem golden_int : IsIntegral ℤ (golden:ℂ) := by
  refine ⟨X^2-(X+1),monic_X_pow_sub ?_,?_⟩
  · exact (degree_add_le ..).trans_lt (by norm_num)
  · change aeval (golden:ℂ) (X^2-(X+1):ℤ[X]) = 0
    rw [map_sub,map_pow,map_add,aeval_X,map_one,golden_eq,sub_self]

theorem golden_conj (w : ℂ) (hc : IsConjRoot ℚ (golden:ℂ) w)
    (hne : w ≠ (golden:ℂ)) : ‖w‖ ≤ 1 := by
  have hd : minpoly ℚ (golden:ℂ) ∣ (X^2-(X+1):ℚ[X]) :=
    minpoly.dvd ℚ (golden:ℂ) (by rw [map_sub,map_pow,map_add,aeval_X,map_one,golden_eq,sub_self])
  have hw : w^2 = w+1 := by
    obtain ⟨q,hq⟩ := hd
    have he := congrArg (aeval w) hq
    rw [map_sub,map_pow,map_add,aeval_X,map_one,map_mul,hc.aeval_eq_zero,zero_mul] at he
    exact sub_eq_zero.mp he
  have he : (w-(golden:ℂ)) * (w+golden-1) = 0 := by linear_combination hw - golden_eq
  have ht := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have h : w*(golden:ℂ) = -1 := by linear_combination (golden:ℂ) * ht - golden_eq
  have hu := congrArg norm h
  rw [norm_mul,norm_neg,norm_one] at hu
  exact (le_mul_of_one_le_right (norm_nonneg _) golden_hi.le).trans_eq hu

theorem golden_cast : (goldenSum:ℂ) = Z golden := by
  rw [goldenSum,Complex.ofReal_tsum,Z]
  exact tsum_congr fun i ↦ by push_cast;rfl

/-- Theorem 1.1, with the field written using the square root generator. -/
theorem golden_exclusion : goldenSum ∉ ℚ⟮Real.sqrt 5⟯ := by
  have h : Z golden ∉ ℚ⟮(golden:ℂ)⟯ :=
    exclusion golden golden_int golden_hi (fun w hw hn _ ↦ golden_conj w hw hn)
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom
  have hh : ℚ⟮Real.sqrt 5⟯ ≤ ℚ⟮(golden:ℂ)⟯.comap f := by
    apply adjoin_simple_le_iff.mpr
    change ((Real.sqrt 5 : ℝ):ℂ) ∈ ℚ⟮(golden:ℂ)⟯
    rw [show ((Real.sqrt 5 : ℝ):ℂ) = (golden:ℂ)+golden-1 by
      unfold golden;push_cast;ring]
    have hg := mem_adjoin_simple_self ℚ (golden:ℂ)
    exact sub_mem (add_mem hg hg) (one_mem _)
  intro hy
  apply h
  rw [← golden_cast]
  exact hh hy

theorem golden_irrational : Irrational goldenSum := by
  rintro ⟨q,hq⟩
  apply golden_exclusion
  rw [← hq]
  exact ℚ⟮Real.sqrt 5⟯.algebraMap_mem q

end LambertAlgebraic
