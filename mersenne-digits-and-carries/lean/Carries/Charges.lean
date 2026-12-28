module
public import Carries.Turning

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory ENNReal
open scoped ENNReal

variable {ι : Type} [Countable ι] {a : ι → Cut → ℝ}

lemma sum_charges (hp : ∀ i u, 0 ≤ a i u) (hi : ∀ i, Integrable (a i) μ)
    (hs : Summable fun i => ∫ u, a i u ∂μ) :
    (∀ᵐ u ∂μ, Summable fun i => a i u) ∧
    Integrable (fun u => ∑' i, a i u) μ ∧
    HasSum (fun i => ∫ u, a i u ∂μ) (∫ u, ∑' i, a i u ∂μ) := by
  have hn (i u) : ‖a i u‖ = a i u := Real.norm_of_nonneg (hp i u)
  have hh : Summable fun i => ∫ u, ‖a i u‖ ∂μ := by simp only [hn]; exact hs
  have hm (i) : AEMeasurable (fun u => ‖a i u‖ₑ) μ := (hi i).aestronglyMeasurable.eNorm
  have ht : (∫⁻ u, ∑' i, ‖a i u‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (i) : ∫⁻ u, ‖a i u‖ₑ ∂μ = ‖∫ u, ‖a i u‖ ∂μ‖ₑ := by
      simp only [← ofReal_norm,hn]
      rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (Eventually.of_forall (hp i)),
        Real.norm_of_nonneg (integral_nonneg (hp i))]
    simp_rw [he]
    exact tsum_eNorm_ne_top_iff_summable_norm.mpr hh.norm
  refine ⟨?_,⟨AEStronglyMeasurable.tsum fun i => (hi i).1,?_⟩,
    hasSum_integral_of_summable_integral_norm hi hh⟩
  · filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) ht] with u hu
    simpa only [hn] using (tsum_eNorm_ne_top_iff_summable_norm
      (f := fun i => a i u)).mp hu.ne
  · exact lt_of_le_of_lt (lintegral_mono (fun u => eNorm_tsum_le_tsum_eNorm)) (lt_top_iff_ne_top.mpr ht)

lemma cyl_int {d} {f : Cut → ℝ} (hf : Cyl d f) (hd : 0 < d) : Integrable f μ :=
  (hf.cont hd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma phase_int {f : Cut → Phase} (hf : Measurable f) : Integrable (fun u => ‖f u‖) μ := by
  refine (integrable_const (1:ℝ)).mono' hf.norm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)

lemma gap_tri {f g h : Cut → Phase} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    gap f h ≤ gap f g + gap g h := by
  unfold gap
  have hi : Integrable (fun u => ‖f u - g u‖) μ := phase_int (hf.sub hg : Measurable (fun u => f u - g u))
  have hj : Integrable (fun u => ‖g u - h u‖) μ := phase_int (hg.sub hh : Measurable (fun u => g u - h u))
  rw [← integral_add hi hj]
  exact integral_mono (phase_int (hf.sub hh)) (hi.add hj) (fun u => norm_sub_le_norm_sub_add_norm_sub _ _ _)

end Carries
