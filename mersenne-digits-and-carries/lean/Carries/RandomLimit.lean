module
public import Carries.Stabilize
public import Mathlib.MeasureTheory.MeasurableSpace.NCard

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

lemma F_measurable (A) : Measurable (F A) := by
  refine measurable_ncard.comp (measurable_set_iff.mpr ?_ : Measurable (divisors A))
  intro d
  change Measurable fun u => d ∈ A ∧ Hits d u
  by_cases hd : d ∈ A
  · simp only [hd,true_and]
    exact (hits_meas d).mem
  simp [hd]

lemma measurable_cost : Measurable cost :=
  Measurable.tsum (fun _ => (wrap_cont.measurable.comp (measurable_const.mul measurable_id)).norm)

namespace Family
variable {Z : Cut → Phase} {E : Set ℕ} (a : Family Z E)

lemma cost_bound (u) (n) :
    cost (N (a.S n) u) ≤ ∑ i ∈ range n, cost (N (a.T i) u) := by
  induction n with
  | zero => simp [a.init,N]
  | succ n ih =>
    rw [a.step,N_union (a.layer n).disj,Pi.add_apply,sum_range_succ]
    exact (cost_add _ _).trans (add_le_add_left ih _)

lemma cost_int (i) : Integrable (fun u => cost (N (a.T i) u)) μ := by
  have ht := (a.layer i).positive
  apply cyl_int _ ht.span_pos
  exact fun _ _ he => congrArg cost (((size_span _).cyl ht.span_pos) he)

lemma total : Summable fun i => ∫ u, cost (N (a.T i) u) ∂μ :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => cost_nonneg _) a.random a.budgets

theorem integrable : Integrable (fun u => cost (F a.A u)) μ := by
  have h := sum_charges (a := fun i u => cost (N (a.T i) u))
    (fun _ _ => cost_nonneg _) a.cost_int a.total
  refine h.2.1.mono' (measurable_cost.comp (Measurable.of_discrete.comp (F_measurable a.A) : Measurable (fun u => (F a.A u:ℝ)))).aestronglyMeasurable ?_
  filter_upwards [h.1,a.fixed] with u hu hv
  obtain ⟨n,hn⟩ := hv.exists
  rw [Real.norm_of_nonneg (cost_nonneg _),← hn]
  exact (a.cost_bound u n).trans (hu.sum_le_tsum _ (fun _ _ => cost_nonneg _))

lemma tendsto_phase (hz : Measurable Z) :
    ∀ᵐ u ∂μ, Tendsto (fun n => phase (a.S n) u) atTop (𝓝 (Z u)) := by
  have hh := sum_charges (a := fun i u => ‖phase (a.S i) u - Z u‖)
    (fun _ _ => norm_nonneg _) (fun i => phase_int ((phase_m (a.positive i)).sub hz)) a.errors
  filter_upwards [hh.1] with u hu
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hu.tendsto_atTop_zero

lemma absolute :
    ∀ᵐ u ∂μ, Summable fun ij : ℕ × ℕ => ‖ray (N (a.T ij.1)) u ij.2‖ := by
  have h (i) := stationary ((((size_span _).cyl (a.layer i).positive.span_pos).cont
    (a.layer i).positive.span_pos).measurable) (a.cost_int i)
  have hs : Summable fun i => ∫ u, ∑' j, ‖ray (N (a.T i)) u j‖ ∂μ := by
    simp_rw [fun i => (h i).2.2]; exact a.total
  have ht := sum_charges (a := fun i u => ∑' j, ‖ray (N (a.T i)) u j‖)
    (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) (fun i => (h i).2.1) hs
  filter_upwards [ht.1,ae_all_iff.mpr fun i => (h i).1] with u hu hv
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hv,hu⟩

end Family

end Carries
