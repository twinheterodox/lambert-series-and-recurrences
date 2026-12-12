module

public import LambertHeight.Height
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Real LambertAlgebraic IntermediateField

def quadratic (a m c : ℕ) : ℤ[X] := C (a:ℤ)*X^2 - C (m:ℤ)*X + C (c:ℤ)

theorem quadratic_eval (a m c : ℕ) (z : ℂ) :
    aeval z (quadratic a m c) = a*z^2-m*z+c := by
  simp [quadratic]

theorem quadratic_irreducible {a m c : ℕ} (ha : 0 < a)
    (hn : ∀ x : ℚ, (a:ℚ)*x^2-m*x+c ≠ 0) :
    Irreducible ((quadratic a m c).map (algebraMap ℤ ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    have he : (quadratic a m c).natDegree = 2 := by
      unfold quadratic
      compute_degree!
      positivity
    rw [he];decide
  · intro x
    rw [IsRoot,eval_map_algebraMap]
    simpa [quadratic] using hn x

theorem quadratic_lead {a : ℕ} (ha : 0 < a) (m c : ℕ) :
    (quadratic a m c).leadingCoeff = a := by
  have he : (quadratic a m c).natDegree = 2 := by
    unfold quadratic
    compute_degree!
    positivity
  rw [leadingCoeff,he]
  simp [quadratic,coeff_X_pow]

theorem quadratic_measure {a m c : ℕ} {x y : ℝ} (ha : 0 < a)
    (hf : Irreducible ((quadratic a m c).map (algebraMap ℤ ℚ))) (hne : x ≠ y)
    (hs : a*(x+y) = (m:ℝ)) (hp : a*(x*y) = (c:ℝ)) :
    measure (quadratic a m c) = a * (max 1 |x| * max 1 |y|) := by
  have hs' : (a:ℂ)*(x+y) = m := by exact_mod_cast hs
  have hp' : (a:ℂ)*(x*y) = c := by exact_mod_cast hp
  have he : conjugates (quadratic a m c) = {(x:ℂ),(y:ℂ)} := by
    ext z
    rw [root_iff hf,quadratic_eval,← hs',← hp',
      show (a:ℂ)*z^2-a*(x+y)*z+a*(x*y) = a*((z-x)*(z-y)) by ring,
      mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
    simp [ha.ne']
  rw [measure,quadratic_lead ha,he,prod_insert (by simpa using hne),prod_singleton]
  simp [Real.norm_eq_abs]

theorem seven_sixths {x : ℝ} (hx : 1 < x) (f : ℤ[X]) (h : measure f < x^(7/6:ℝ))
    (hp : 0 < measure f) :
    log (measure f)/(places x*log ‖(x:ℂ)‖) < 352*π^2/2889 := by
  have hx' := zero_lt_one.trans hx
  have ht := log_lt_log hp h
  rw [Real.log_rpow hx'] at ht
  rw [places,ite_eq_left (by simp),Nat.cast_one,one_mul,Complex.norm_real,Real.norm_of_nonneg hx'.le]
  exact ((div_lt_iff₀ (log_pos hx)).mpr ht).trans (by nlinarith [pi_gt_d2])

theorem power_test {x m : ℝ} (_hm : 0 < m) (hx : 0 < x) (h : m^6 < x^7) :
    m < x^(7/6:ℝ) := by
  have ht : (x^(7/6:ℝ))^6 = x^7 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [← ht] at h
  exact lt_of_pow_lt_pow_left₀ 6 (by positivity) h

end LambertHeight
