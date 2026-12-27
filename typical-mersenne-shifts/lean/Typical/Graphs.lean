module
public import Typical.Relation

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Polynomial

lemma eval_analytic (p : Polynomial ℚ) (t : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => aeval x p) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact analyticAt_const.mul (analyticAt_id.pow _)

lemma equation_analytic (P : Eqn) (z : ℝ × ℝ) : AnalyticAt ℝ (equation P) z := by
  unfold equation spec
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,eval_mul,eval_C,eval_pow,eval_X]
    exact ((eval_analytic a z.1).comp (analyticAt_fst)).mul (analyticAt_snd.pow _)

def regularPoint (P : Eqn) (z : ℝ × ℝ) :=
  equation P z = 0 ∧ (derivative (spec P z.1)).eval z.2 ≠ 0

def branch (g : ℝ → ℝ) (z : ℝ × ℝ) := AnalyticAt ℝ g z.1 ∧ g z.1 = z.2 ∧
  ∃ P : Eqn, P ≠ 0 ∧ ∀ᶠ x in 𝓝 z.1, equation P (x,g x) = 0

lemma graph_point {P : Eqn} {z : ℝ × ℝ} (hz : regularPoint P z) :
    ∃ g, ∀ᶠ v in 𝓝 z, regularPoint P v → branch g v := by
  obtain ⟨t,y⟩ := z
  have a : ContDiffAt ℝ ⊤ (equation P) (t,y) := (equation_analytic P _).contDiffAt
  let d := (derivative (spec P t)).eval y
  have b : HasFDerivAt (fun x : ℝ => (t,x)) (.inr ℝ ℝ ℝ) y :=
    (hasFDerivAt_const (𝕜:=ℝ) t y).prodMk (hasFDerivAt_id _)
  have c : HasFDerivAt (fun x : ℝ => equation P (t,x)) (.toSpanSingleton ℝ d) y :=
    ((spec P t).hasDerivAt y).hasFDerivAt
  have inv : (fderiv ℝ (equation P) (t,y) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    have k := ((a.differentiableAt (by simp)).hasFDerivAt.comp y b).unique c
    change (fderiv ℝ (equation P) (t,y) ∘L .inr ℝ ℝ ℝ) = _ at k
    rw [k,ContinuousLinearMap.isInvertible_iff_isHomeomorph]
    exact (Homeomorph.mulRight₀ d hz.2).isHomeomorph
  have pn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let g := a.implicitFunction pn inv
  have hg : AnalyticAt ℝ g t := (a.contDiffAt_implicitFunction pn inv).analyticAt
  have h : ∀ᶠ x in 𝓝 t, equation P (x,g x) = 0 := by
    simpa only [hz.1] using a.eventually_apply_implicitFunction pn inv
  refine ⟨g,?_⟩
  have e : Tendsto Prod.fst (𝓝 (t,y)) (𝓝 t) := continuous_fst.tendsto _
  filter_upwards [e.eventually hg.eventually_analyticAt,e.eventually h.eventually_nhds,
    a.eventually_apply_eq_iff_implicitFunction pn inv] with v hv he hi hr
  refine ⟨hv,hi.mp (hr.1.trans hz.1.symm),P,?_,he⟩
  intro zero
  apply hz.2
  simp [spec,zero]

end Typical
