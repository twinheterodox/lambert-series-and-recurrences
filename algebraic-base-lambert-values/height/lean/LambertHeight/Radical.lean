module

public import LambertHeight.Quadratic

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Real LambertAlgebraic IntermediateField

def radical : ℝ := 3 + sqrt 3

def radicalSum : ℝ := ∑' n : ℕ, ((n:ℝ)+1)^2 / (radical^(n+1)-1)

theorem radical_irreducible :
    Irreducible ((quadratic 1 6 6).map (algebraMap ℤ ℚ)) := by
  apply quadratic_irreducible (by decide)
  intro x hx
  norm_num at hx
  have hs : IsSquare (3:ℚ) := ⟨x-3,by nlinarith⟩
  exact (show Nat.Prime 3 by decide).not_isSquare (Rat.isSquare_natCast_iff.mp (by simpa only [Nat.cast_ofNat] using hs))

theorem radical_complex : Z radical ∉ ℚ⟮(radical:ℂ)⟯ := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hn := sqrt_nonneg (3:ℝ)
  let y := 3-sqrt 3
  have hx : 33/7 < radical := by unfold radical;nlinarith
  have hy : 1 < y := by unfold y;nlinarith
  have he : radical ≠ y := by unfold radical y;nlinarith
  have hx' : 1 < radical := by linarith
  have hv : radical*y = 6 := by unfold radical y;nlinarith
  have hm : measure (quadratic 1 6 6) = 6 := by
    rw [quadratic_measure (by decide) radical_irreducible he (by unfold radical y;norm_num)
      (by simpa using hv),abs_of_pos (by linarith : 0 < radical),abs_of_pos (by linarith : 0 < y),
      max_eq_right hx'.le,max_eq_right hy.le,hv]
    norm_num
  apply exclusion _ _ radical_irreducible
  · rw [quadratic_eval]
    have h : radical^2-6*radical+6 = 0 := by unfold radical;nlinarith
    norm_num
    exact_mod_cast h
  · rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ radical)]
    exact hx'
  · apply seven_sixths hx'
    · rw [hm]
      apply power_test (by norm_num) (by linarith)
      exact lt_trans (by norm_num : (6:ℝ)^6 < (33/7:ℝ)^7)
        (pow_lt_pow_left₀ hx (by norm_num) (by decide))
    · rw [hm];norm_num

theorem radical_cast : (radicalSum:ℂ) = Z radical := by
  rw [radicalSum,Complex.ofReal_tsum,Z]
  exact tsum_congr fun i ↦ by push_cast;rfl

/-- Corollary 1.2 in the real quadratic field. -/
theorem radical_exclusion : radicalSum ∉ ℚ⟮Real.sqrt 3⟯ := by
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have hh : ℚ⟮Real.sqrt 3⟯ ≤ ℚ⟮(radical:ℂ)⟯.comap f := by
    apply adjoin_simple_le_iff.mpr
    change ((Real.sqrt 3 : ℝ):ℂ) ∈ ℚ⟮(radical:ℂ)⟯
    rw [show ((Real.sqrt 3 : ℝ):ℂ) = (radical:ℂ)-3 by unfold radical;push_cast;ring]
    exact sub_mem (mem_adjoin_simple_self ℚ (radical:ℂ)) (by norm_num)
  intro hy
  apply radical_complex
  rw [← radical_cast]
  exact hh hy

end LambertHeight
