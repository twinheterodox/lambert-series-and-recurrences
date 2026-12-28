module
public import Carries.Binary

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal
variable {Z : Cut → Phase} {A B : Set Cut} {d : ℕ}

lemma integrable_digit (ha : MeasurableSet A) : Integrable (digit A) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (digit_meas ha).aestronglyMeasurable
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (digit_bound _ _).1]; exact (digit_bound A u).2

lemma integral_digit (ha : MeasurableSet A) : ∫ u, digit A u ∂μ = μ.real A := by
  simpa [digit,Set.indicator] using (integral_indicator_one (μ := μ) ha)

lemma integrable_lift (hz : Measurable Z) : Integrable (fun u => lift (Z u)) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' (lift_meas.comp hz).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (lift_mem _).1]; exact (lift_mem _).2.le

lemma Cyl.digit (ha : Cyl d (· ∈ A)) : Cyl d (Carries.digit A) := by
  intro u v he
  unfold Carries.digit
  simp only [ha he]

lemma integral_mismatch (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ∫ u, |digit A u - digit B u| ∂μ = μ.real {u | (u ∈ A) ≠ (u ∈ B)} := by
  have he : (fun u => |digit A u - digit B u|) = digit {u | (u ∈ A) ≠ (u ∈ B)} := by
    funext u
    by_cases hu : u ∈ A <;> by_cases hv : u ∈ B <;> simp [digit,hu,hv]
  rw [he]
  apply integral_digit
  have h : {u | (u ∈ A) ≠ (u ∈ B)} = A \ B ∪ B \ A := by
    ext u
    by_cases hu : u ∈ A <;> by_cases hv : u ∈ B <;> simp [hu,hv]
  rw [h]; exact (ha.diff hb).union (hb.diff ha)

lemma approximation (hz : Factor Z) (ha : Cyl d (· ∈ A)) (hd : 0 < d) :
    ∫ u, ‖wrap (binary (digit A) u) - Z u‖ ∂μ ≤
      μ.real {u | (u ∈ first Z) ≠ (u ∈ A)} := by
  let f := digit A
  let g := fun u => |lift (Z u) - binary f u|
  let m := fun u => |digit (first Z) u - f u|
  have hc := ha.digit.cont hd
  have hg : Integrable g μ := ((integrable_lift hz.1).sub
    ((ha.digit.binary.cont hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).abs
  have hm : Integrable m μ := ((integrable_digit hz.first_meas).sub
    (integrable_digit (ha.measurableSet hd))).abs
  have hi := (measurePreserving_add_right μ (1:Cut)).integrable_comp_of_integrable hg
  have he : ∀ᵐ u ∂μ, 2*g u ≤ m u + g (u+1) := by
    filter_upwards [hz.code] with u hu
    unfold g m
    rw [← abs_of_pos (show (0:ℝ)<2 by norm_num),← abs_mul,mul_sub,hu,binary_step hc,
      add_sub_add_comm]
    exact abs_add_le _ _
  have ht := integral_mono_ae (hg.const_mul 2) (hm.add hi) he
  simp only [Pi.add_apply] at ht
  rw [integral_const_mul,integral_add hm hi,Function.comp_def,
    integral_add_right_eq_self] at ht
  rw [← integral_mismatch hz.first_meas (ha.measurableSet hd)]
  refine le_trans (b := ∫ u, g u ∂μ) ?_ (by change _ ≤ ∫ u, m u ∂μ; linarith)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg
  filter_upwards with u
  change ‖wrap (binary f u) - Z u‖ ≤ |lift (Z u) - binary f u|
  rw [abs_sub_comm]
  simpa [ρ,wrap_sub] using rho_abs (binary f u-lift (Z u))

theorem Factor.periodic {ε : ℝ} (hz : Factor Z) (he : 0 < ε) :
    ∃ (d : ℕ) (r : ℝ) (g : Cut → Phase), 0 < d ∧ Orbit d r g ∧
      ∫ u, ‖g u - Z u‖ ∂μ ≤ ε := by
  obtain ⟨d,A,hd,ha,hm⟩ := approximate_set hz.first_meas he
  refine ⟨d,_,_,hd,ha.digit.orbit hd (wrap_digit A), (approximation hz ha hd).trans ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal he.le)

end Carries
