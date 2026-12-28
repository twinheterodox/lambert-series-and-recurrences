module
public import Carries.Definitions
public import Carries.RandomLimit
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

namespace Family
variable {Z : Cut → Phase} {E : Set ℕ} (a : Family Z E)

lemma ray_bound (u n j) :
    ‖ray (N (a.S n)) u j‖ ≤ ∑ i ∈ range n, ‖ray (N (a.T i)) u j‖ := by
  induction n with
  | zero => simp [a.init,N,ray]
  | succ n ih =>
    rw [a.step,N_union (a.layer n).disj,sum_range_succ]
    simp only [ray,Pi.add_apply,mul_add,wrap_add]
    exact (norm_add_le _ _).trans (add_le_add_left ih _)

lemma ray_fixed : ∀ᵐ u ∂μ, ∀ j, ∀ᶠ n in atTop, ray (N (a.S n)) u j = observed a.A u j := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [(measurePreserving_add_right μ (↑(j+1:ℕ):Cut)).quasiMeasurePreserving.ae
    a.fixed] with u hu
  filter_upwards [hu] with n hn
  unfold ray observed
  rw [hn]

theorem realization (hz : Measurable Z) : ∀ᵐ u ∂μ,
    Summable (fun j => ‖observed a.A u j‖) ∧ HasSum (observed a.A u) (Z u) := by
  filter_upwards [a.ray_fixed,a.absolute,a.tendsto_phase hz] with u hf ha hp
  have hs : Summable (fun j => ∑' i, ‖ray (N (a.T i)) u j‖) := ha.prod_symm.prod
  have hb (n j : ℕ) : ‖ray (N (a.S n)) u j‖ ≤ ∑' i, ‖ray (N (a.T i)) u j‖ :=
    (a.ray_bound u n j).trans ((ha.prod_symm.prod_factor j).sum_le_tsum _ fun _ _ => norm_nonneg _)
  have hg : Summable (fun j => ‖observed a.A u j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hs
    obtain ⟨n,hn⟩ := (hf j).exists
    rw [← hn]; exact hb n j
  have hl := tendsto_tsum_of_dominated_convergence (f := fun n => ray (N (a.S n)) u)
    (g := observed a.A u) hs (fun j => tendsto_const_nhds.congr' ((hf j).mono fun _ h => h.symm))
    (Eventually.of_forall hb)
  have ht : Tendsto (fun n => phase (a.S n) u) atTop (𝓝 (∑' j, observed a.A u j)) := by
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    have hn := a.positive n
    exact (turn_sum (((size_span _).cyl hn.span_pos).cont hn.span_pos) u).tsum_eq
  exact ⟨hg,(tendsto_nhds_unique ht hp) ▸ hg.of_norm.hasSum⟩

end Family

end Carries
