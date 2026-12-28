module
public import Carries.Alone

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def SmallMean (C c : ℝ) := ∀ t : ℝ, 0 ≤ t → t ≤ c →
  moment C t + mixBound C t ≤ 13/8*t

lemma small_mean (C : ℝ) : ∃ c : ℝ, 0 < c ∧ SmallMean C c := by
  let f := fun t : ℝ => t + C*Real.sqrt t + (C+1)^2*t + 2*(C+1)*Real.sqrt (t/2)
  have hf : Continuous f := by unfold f; fun_prop
  have hp : f 0 < 1/8 := by simp [f]
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (gt_mem_nhds hp))
  refine ⟨δ/2,by positivity,fun t ht hu => ?_⟩
  have h := hd (y := t) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht]; linarith)
  change f t < 1/8 at h
  unfold f at h
  unfold moment mixBound
  rw [add_sq,Real.sq_sqrt (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h.le ht]

variable {A : Set Cut} {s D J : ℕ} {t C c : ℝ}

lemma score_mean (ha : Cyl D (digit A)) (hd : 0 < D) (s : ℕ) (w : Cut)
    (ht : (∫ u, win (8*s) (digit A) u ∂μ) = t) :
    Integrable (score A s w) μ ∧
    (∫ u, score A s w u ∂μ) = 7/4*t -
      (∫ u, win (8*s) (digit A) u ^ 2 ∂μ) -
      (∫ u, win (8*s) (digit A) u * win (8*s) (digit A) (u+w) ∂μ) := by
  have h := ha.win (8*s)
  have h1 := (cyl_int h hd).const_mul (2:ℝ)
  have h2 := cyl_int h.square hd
  have h3 := cyl_int (h.times (h.shift w)) hd
  have h4 := cyl_int (ha.win s) hd
  have h5 := cyl_int ((ha.win s).shift ↑(7*s:ℕ)) hd
  refine ⟨((((h1.sub h2).sub h3).sub h4).sub h5),?_⟩
  unfold score
  erw [integral_sub ((((h1.sub h2).sub h3).sub h4)) h5,integral_sub ((h1.sub h2).sub h3) h4,
    integral_sub (h1.sub h2) h3,integral_sub h1 h2,integral_const_mul,
    integral_add_right_eq_self (win s (digit A)) _,win_mean (cyl_int ha hd) s,ht]
  rw [win_mean (cyl_int ha hd)] at ht
  push_cast at ht
  linarith

theorem VisitBound.isolate (hc : VisitBound C) (hc' : 0 < C) (hsm : SmallMean C c)
    (hd : 0 < D) (hj : J ∣ D) (ha : Val D (fun u => u ∈ A))
    (hs : ∀ u ∈ A, u+(J:Cut) ∉ A)
    (ht : 8*(s:ℝ)*μ.real A = t) (hu : t ≤ c) :
    ∃ i : ℕ, Integrable (score A s (J*(i:Cut))) μ ∧
      t/8 ≤ ∫ u, score A s (J*(i:Cut)) u ∂μ := by
  have hv := ha.cyl hd
  have he : (∫ u, win (8*s) (digit A) u ∂μ) = t := by
    rw [win_mean (cyl_int hv.digit hd),integral_digit (hv.measurableSet hd)]
    simpa using ht
  have hl : Even (8*s) := Even.mul_right (by decide : Even 8) s
  obtain ⟨i,hi⟩ := hc.resample hc' hd hj ha hs hl he
  obtain ⟨h1,h2⟩ := score_mean hv.digit hd s (J*(i:Cut)) he
  have h3 := hc.win_sq hd ha hl
  rw [he] at h3
  have hp : 0 ≤ t := he ▸ integral_nonneg (win_nn _ _)
  exact ⟨i,h1,by linarith [hsm t hp hu]⟩

end Carries
