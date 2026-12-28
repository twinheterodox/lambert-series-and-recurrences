module
public import Carries.Definitions
public import Carries.ContinuousMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory

variable {f : Cut × Phase → ℝ} {Z g : Cut → Phase} {ε M : ℝ}

def Control (f : Cut × Phase → ℝ) (ε M : ℝ) :=
  ∀ u z w, |f (u,z) - f (u,w)| ≤ ε + M * ‖z-w‖

lemma test_control (hf : Continuous f) (he : 0 < ε) : ∃ M, 0 ≤ M ∧ Control f ε M := by
  let K := {p : Cut × Phase × Phase | ε ≤ |f (p.1,p.2.1) - f (p.1,p.2.2)|}
  by_cases hn : K.Nonempty
  · have hk : IsCompact K := IsClosed.isCompact (isClosed_le continuous_const (by fun_prop))
    obtain ⟨⟨u,z,w⟩,h,hmin⟩ := hk.exists_isMinOn hn
      (f := fun p => ‖p.2.1-p.2.2‖) (by fun_prop)
    have hz : z ≠ w := by
      intro hh; change ε ≤ |f (u,z) - f (u,w)| at h; simp [hh,he.not_ge] at h
    have hd : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    obtain ⟨B,hB⟩ := (isCompact_range hf).isBounded.exists_norm_le
    have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ (Set.mem_range_self (u,z)))
    refine ⟨(B+B)/‖z-w‖,by positivity,fun v a b => ?_⟩
    by_cases ha : ε ≤ |f (v,a) - f (v,b)|
    · have hm : ‖z-w‖ ≤ ‖a-b‖ := hmin (a := (v,a,b)) ha
      have hl := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (B+B)/‖z-w‖)
      rw [div_mul_cancel₀ _ hd.ne'] at hl
      rw [← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans ((add_le_add (hB _ (Set.mem_range_self _))
        (hB _ (Set.mem_range_self _))).trans (by linarith))
    exact (lt_of_not_ge ha).le.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨0,le_rfl,fun u z w => ?_⟩
  rw [zero_mul,add_zero]
  exact le_of_not_ge fun h => hn ⟨(u,z,w),h⟩

lemma graph_int (hf : Continuous f) (hz : Measurable Z) : Integrable (fun u => f (u,Z u)) μ := by
  obtain ⟨B,hB⟩ := (isCompact_range hf).isBounded.exists_norm_le
  exact (integrable_const B).mono' (hf.measurable.comp
    (measurable_id.prodMk hz)).aestronglyMeasurable
    (Eventually.of_forall fun _ => hB _ (Set.mem_range_self _))

lemma Control.random (h : Control f ε M) (hf : Continuous f) (hg : Measurable g) (hz : Measurable Z) :
    |(∫ u, f (u,g u) ∂μ) - ∫ u, f (u,Z u) ∂μ| ≤ ε + M * gap g Z := by
  have hi := graph_int hf hg
  have hj := graph_int hf hz
  have hk : Integrable (fun u => ‖g u-Z u‖) μ := phase_int (hg.sub hz)
  refine (integral_distance hi hj).trans ((integral_mono (hi.sub hj).abs
    ((integrable_const ε).add (hk.const_mul M)) (fun u => h u (g u) (Z u))).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const ε) (hk.const_mul M),integral_const,probReal_univ,one_smul,
    integral_const_mul]; rfl

lemma Control.ordinary {X d : ℕ} {r} (h : Control f ε M) (hg : Orbit d r g)
    (hx : 0 < X) (y : ℝ) :
    |mean X (fun m => f (↑(m+1:ℕ),wrap (2^(m+1)*y))) - cuts (fun u => f (u,g u)) X| ≤
      ε + M * mean X (phaseRadius (y-r)) := by
  refine (mean_dist _ _ X).trans ((mean_mono (g := fun m => ε + M * phaseRadius (y-r) m)
    (fun m _ => ?_)).trans_eq ?_)
  · dsimp only
    rw [hg.2,phaseRadius,mul_sub,ρ,wrap_sub]
    exact h _ _ _
  rw [mean_add,mean_const hx,mean_scale]

end Carries
