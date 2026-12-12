module

public import WeightedLucas.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace WeightedLucas
open scoped goldenRatio
open Real IntermediateField Polynomial

theorem binet (n : ℕ) : (lucas n:ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lucas];norm_num
  | one => simp [lucas,goldenRatio_add_goldenConj]
  | more n h k =>
    rw [lucas,Nat.cast_add,k,h,pow_add φ n 2,pow_add ψ n 2,goldenRatio_sq,goldenConj_sq]
    ring

theorem even_conj (a : ℕ) : ψ^(2*a) = (φ^(2*a))⁻¹ := by
  rw [← inv_pow,inv_goldenRatio,pow_mul,pow_mul,neg_sq]

theorem stride (a : ℕ) : weighted a = beta (φ^(2*a)) := by
  unfold weighted beta
  refine tsum_congr fun n ↦ ?_
  rw [binet,show 2*a*(n+1)=2*(a*(n+1)) by ring,even_conj,← mul_assoc,pow_mul]

theorem quadratic {b : ℝ} (hb : 1 < b) {m : ℕ} (hm : (m:ℝ) = b+b⁻¹) :
    IsIntegral ℤ b ∧ ∀ w : ℂ, IsConjRoot ℚ (b:ℂ) w → w ≠ (b:ℂ) → ‖w‖ ≤ 1 := by
  have hp : 0 < b := by linarith
  have he : b^2+1 = (m:ℝ)*b := by rw [hm];field_simp
  have hc : (b:ℂ)^2+1 = (m:ℂ)*b := by exact_mod_cast he
  constructor
  · refine ⟨X^2-(C (m:ℤ)*X-1),monic_X_pow_sub ?_,?_⟩
    · apply (degree_sub_le ..).trans_lt
      exact max_lt ((degree_mul_le ..).trans_lt ((add_le_add_left degree_C_le _).trans_lt (by norm_num))) (by norm_num)
    · change aeval b (X^2-(C (m:ℤ)*X-1):ℤ[X]) = 0
      simp only [map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one,algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast]
      linarith
  · intro w hw hn
    have hd : minpoly ℚ (b:ℂ) ∣ (X^2+1-C (m:ℚ)*X:ℚ[X]) :=
      minpoly.dvd ℚ (b:ℂ) (by simp [hc])
    obtain ⟨q,hq⟩ := hd
    have h := congrArg (aeval w) hq
    simp only [map_sub,map_mul,map_add,map_pow,aeval_X,map_one,hw.aeval_eq_zero,
      zero_mul,map_natCast] at h
    have eq : (w-(b:ℂ))*(w+b-m) = 0 := by linear_combination h-hc
    have e := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hn)
    have hu : w*(b:ℂ) = 1 := by linear_combination (b:ℂ)*e - hc
    have ht := congrArg norm hu
    rw [norm_mul,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at ht
    exact (le_mul_of_one_le_right (norm_nonneg _) hb.le).trans_eq ht

theorem generated (a : ℕ) (ha : 1 ≤ a) : ℚ⟮√5⟯ ≤ ℚ⟮φ^(2*a)⟯ := by
  apply adjoin_simple_le_iff.mpr
  have h := coe_fib_eq (2*a)
  rw [even_conj] at h
  have hb : 1 < φ^(2*a) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  have hn : 0 < φ^(2*a) - (φ^(2*a))⁻¹ :=
    sub_pos.mpr ((inv_lt_one_of_one_lt₀ hb).trans hb)
  have hf : 0 < (Nat.fib (2*a):ℝ) := by rw [h];positivity
  have he : √5 = (φ^(2*a)-(φ^(2*a))⁻¹)/(Nat.fib (2*a):ℝ) := by
    apply (eq_div_iff hf.ne').mpr
    rw [h];field_simp
  rw [he]
  have hg := mem_adjoin_simple_self ℚ (φ^(2*a))
  exact div_mem (sub_mem hg (inv_mem hg)) (IntermediateField.natCast_mem _ _)

end WeightedLucas
