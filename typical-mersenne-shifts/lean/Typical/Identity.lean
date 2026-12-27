module
public import Typical.Residue
public import Typical.Graphs

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Polynomial

def expr (A : Bits) (P : Eqn) (z : ℂ) :=
  ∑ i ∈ range (P.natDegree+1), (aeval z (P.coeff i)) * (series A z)^i

lemma eval_complex (p : Polynomial ℚ) (t : ℝ) :
    aeval (t:ℂ) p = (aeval t p : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp [h,k]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

lemma expr_real (A : Bits) (P : Eqn) (t : ℝ) :
    expr A P t = (equation P (t,value t A) : ℂ) := by
  simp only [equation,spec,eval_map,eval₂_eq_sum_range,expr,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,eval_complex,series_real]
  rfl

lemma analytic_coeff (p : Polynomial ℚ) (t : ℂ) :
    AnalyticAt ℂ (fun x : ℂ => aeval x p) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact analyticAt_const.mul (analyticAt_id.pow _)

lemma identity {A : Bits} {P : Eqn} {t : ℝ} (ht : t < 2)
    (h : ∀ᶠ x in 𝓝 t, equation P (x,value x A) = 0) :
    ∀ z ∈ plane, expr A P z = 0 := by
  have a : AnalyticOnNhd ℂ (expr A P) plane := by
    intro z hz
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (analytic_coeff _ z).mul ((analytic_series A z hz).pow i)
  have b := (Set.countable_range pole).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have he : Tendsto Complex.ofReal (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    rw [nhdsWithin,nhdsWithin]
    apply tendsto_inf.mpr
    exact ⟨(Complex.continuous_ofReal.tendsto t).mono_left inf_le_left,
      tendsto_principal.mpr (Eventually.mono (mem_inf_of_right (mem_principal.mpr Set.Subset.rfl))
        (fun x hx => Complex.ofReal_injective.ne hx))⟩
  apply a.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const b.isConnected.isPreconnected
    (in_plane ht)
  apply he.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with x hx
  simp only [expr_real,hx,Complex.ofReal_zero]

lemma pole_top_limit {A : Bits} {n : ℕ} (ha : A n = true) (P : Eqn) :
    Tendsto (fun z => (pole n-z)^P.natDegree * expr A P z) (𝓝[≠] (pole n))
      (𝓝 (aeval (pole n) P.leadingCoeff)) := by
  have h (i : ℕ) (hi : i ∈ range (P.natDegree+1)) :
      Tendsto (fun z => (pole n-z)^P.natDegree *
        (aeval z (P.coeff i) * (series A z)^i)) (𝓝[≠] (pole n))
          (𝓝 (if i = P.natDegree then aeval (pole n) P.leadingCoeff else 0)) := by
    have k := (analytic_coeff (P.coeff i) (pole n)).continuousAt
    have b := ((singular n).pow (P.natDegree-i)).mul
      (Tendsto.mul (k.continuousWithinAt (s:={pole n}ᶜ)) ((pole_limit ha).pow i))
    have c : (0:ℂ)^(P.natDegree-i) * (aeval (pole n) (P.coeff i) * 1^i) =
        (if i = P.natDegree then aeval (pole n) P.leadingCoeff else 0) := by
      have := mem_range.mp hi
      by_cases e : i = P.natDegree
      · simp [e]
      · simp [e,zero_pow (by omega : P.natDegree-i ≠ 0)]
    rw [← c]
    apply b.congr
    intro z
    rw [mul_pow,show (pole n-z)^P.natDegree = (pole n-z)^(P.natDegree-i)*(pole n-z)^i
      from by rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]]
    ring
  simpa only [expr,mul_sum,sum_ite_eq',mem_range,Nat.lt_succ_self,↓reduceIte] using
    tendsto_finsetSum _ h

end Typical
