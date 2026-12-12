module

public import LambertHeight.Exterior
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Filter Asymptotics LambertAlgebraic QZeta3.Generic

theorem real_eval (f : ℤ[X]) (x : ℝ) : ‖aeval (x:ℂ) f‖ = ‖(f.map (algebraMap ℤ ℝ)).eval x‖ := by
  rw [← Complex.norm_real]
  congr 1
  rw [eval_map_algebraMap,← Complex.ofRealHom_eq_coe]
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℝ ℂ) (x := x) f)

theorem degree_test (f : ℤ[X]) (n : ℕ) (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ x : ℝ in atTop, ‖aeval (x:ℂ) f‖ ≤ c * x^n) : f.natDegree ≤ n := by
  by_contra! hn
  let F := f.map (algebraMap ℤ ℝ)
  have he : F.natDegree = f.natDegree := natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) _
  have hn' : F ≠ 0 := fun e ↦ by rw [e,natDegree_zero] at he;omega
  have hl : (X^n : ℝ[X]).degree < F.degree := by
    rw [degree_X_pow,degree_eq_natDegree hn',he]
    exact_mod_cast hn
  have hs := (isLittleO_atTop_of_degree_lt _ _ hl).bound
    (show 0 < 1/(2*c) by positivity)
  obtain ⟨x,hx,hf,hg⟩ := ((eventually_gt_atTop (0:ℝ)).and (h.and hs)).exists
  rw [real_eval] at hf
  rw [eval_pow,eval_X,Real.norm_of_nonneg (by positivity),one_div,← div_eq_inv_mul,
    le_div_iff₀ (by positivity)] at hg
  change ‖F.eval x‖ ≤ _ at hf
  linarith [show 0 < c*x^n by positivity]

theorem poly_bound (f : ℤ[X]) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ‖aeval (x:ℂ) f‖ ≤ c*x^f.natDegree := by
  let F := f.map (algebraMap ℤ ℝ)
  have hl : F.degree ≤ (X^f.natDegree : ℝ[X]).degree := by
    rw [degree_X_pow]
    exact degree_le_of_natDegree_le natDegree_map_le
  obtain ⟨c,hc,h⟩ := (isBigO_atTop_of_degree_le _ _ hl).exists_pos
  refine ⟨c,hc,?_⟩
  filter_upwards [h.bound,eventually_gt_atTop (0:ℝ)] with x hx hp
  rw [real_eval]
  simpa only [eval_pow,eval_X,Real.norm_of_nonneg (by positivity : 0 ≤ x^f.natDegree)] using hx

def substitute (g : ℤ[X]) (h : ℤ) (K : ℕ) : ℤ[X] :=
  ∑ i ∈ range (K+1), integralCoeff K i * g^i * C h^(K-i)

theorem substitute_eval (g : ℤ[X]) {h : ℤ} (hh : h ≠ 0) (K : ℕ) (z : ℂ) :
    aeval z (substitute g h K) = (h:ℂ)^K * auxiliary K z (aeval z g / h) := by
  have hp : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  rw [substitute,map_sum,auxiliary,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [map_mul,map_pow,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,div_pow]
  rw [pow_sub₀ _ hp (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring


theorem substitute_degree (g : ℤ[X]) {h : ℤ} (hh : h ≠ 0) (K : ℕ) :
    (substitute g h K).natDegree ≤ (cyclotomicClearing K).natDegree + g.natDegree*K := by
  obtain ⟨a,ha,hg⟩ := poly_bound g
  obtain ⟨b,hb,hC⟩ := poly_bound (cyclotomicClearing K)
  have hp : 0 < ‖(h:ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hh)
  have hR : 0 < radiusCost 2 := zero_lt_one.trans_le (above_one 2)
  have hm : 0 ≤ majorant 2 := (mass_nonneg (2:ℂ)).trans
    (outside_mass (by norm_num : (1:ℝ) < 2) (by simp))
  let A := 2*majorant 2 + a/‖(h:ℂ)‖
  have hA : 0 < A := by unfold A; positivity
  apply degree_test _ _ (‖(h:ℂ)‖^K * (b * ((2*radiusCost 2)^(K^2) * A^K))) (by positivity)
  filter_upwards [hg,hC,eventually_ge_atTop (2:ℝ)] with x hx hc hs
  have hx' : 2 ≤ ‖(x:ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg (by linarith)];exact hs
  have ht : 1 ≤ x^g.natDegree := one_le_pow₀ (by linarith)
  have hy : 2*majorant 2 + ‖aeval (x:ℂ) g / (h:ℂ)‖ ≤ A*x^g.natDegree := by
    rw [norm_div,show A = 2*majorant 2 + a/‖(h:ℂ)‖ by rfl,add_mul,div_mul_eq_mul_div]
    exact add_le_add (le_mul_of_one_le_right (by positivity) ht) (div_le_div_of_nonneg_right hx hp.le)
  rw [substitute_eval g hh,norm_mul,norm_pow]
  have hx0 : 0 < x := by linarith
  refine (mul_le_mul_of_nonneg_left ((exterior (by norm_num) hx' K _).trans
    (mul_le_mul hc (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy K)
      (by positivity)) (by positivity) (by positivity))) (by positivity)).trans_eq ?_
  rw [pow_add,pow_mul,mul_pow A]
  ring

end LambertHeight
