module
public import Carries.Ordinary

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {d X : ℕ} {f g : ℕ → ℝ} {B : ℝ}

lemma mean_dist (f g : ℕ → ℝ) (X) :
    |mean X f - mean X g| ≤ mean X (fun n => |f n - g n|) := by
  rw [← mean_sub,mean,abs_div,abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

lemma mean_periodic (hf : Function.Periodic f d) (hd : 0 < d) (hb : ∀ n, |f n| ≤ B) :
    Tendsto (fun X => mean X f) atTop (𝓝 (mean d f)) := by
  have ht : Tendsto (fun X : ℕ => (d:ℝ)*(B+B)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [eventually_gt_atTop 0] with X hx
  have ha := periodic_upper (f := fun n => B+f n) (c := B+B)
    (fun n => by simp only [hf n]) hd hx (fun i => by linarith [(abs_le.mp (hb i)).1])
    (fun i => by linarith [(abs_le.mp (hb i)).2])
  have hc := periodic_upper (f := fun n => B-f n) (c := B+B)
    (fun n => by simp only [hf n]) hd hx (fun i => by linarith [(abs_le.mp (hb i)).2])
    (fun i => by linarith [(abs_le.mp (hb i)).1])
  rw [mean_add,mean_add,mean_const hx,mean_const hd] at ha
  rw [mean_sub,mean_sub,mean_const hx,mean_const hd] at hc
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith,by linarith⟩

def cuts (h : Cut → ℝ) (X : ℕ) := mean X (fun m => h (↑(m+1:ℕ)))

lemma Cyl.average {h : Cut → ℝ} (hh : Cyl d h) (hd : 0 < d) :
    Tendsto (cuts h) atTop (𝓝 (∫ u, h u ∂μ)) := by
  obtain ⟨B,hB⟩ := (isCompact_range (hh.cont hd)).isBounded.exists_norm_le
  rw [sample_integral hh hd]
  refine mean_periodic ?_ hd (fun m => hB _ (Set.mem_range_self _))
  intro n
  dsimp only
  rw [show n+d+1 = n+1+d by omega]
  exact hh.periodic _

lemma approx_cyl {h : Cut → ℝ} (hh : Continuous h) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : ℕ) (g : Cut → ℝ), 0 < d ∧ Cyl d g ∧ ∀ u, |h u - g u| ≤ ε := by
  let K := {x : Cut × Cut | ε ≤ |h x.1 - h x.2|}
  have hk : IsCompact K :=
    (isClosed_le continuous_const ((hh.comp continuous_fst).sub (hh.comp continuous_snd)).abs).isCompact
  obtain ⟨d,hd,hn⟩ := separate_mod hk continuous_fst continuous_snd (by
    rintro ⟨u,v⟩ (hl : ε ≤ |h u - h v|) (e : u = v)
    simp [e,he.not_ge] at hl)
  refine ⟨d,fun u => h (rep d hd u),hd,?_,fun u => le_of_not_gt fun hu =>
    hn (u,_) hu.le (same_rep hd u)⟩
  intro u v huv
  simp only [rep,huv hd]

lemma integral_distance {h l : Cut → ℝ} (hh : Integrable h μ) (hl : Integrable l μ) :
    |(∫ u, h u ∂μ) - ∫ u, l u ∂μ| ≤ ∫ u, |h u - l u| ∂μ := by
  rw [← integral_sub hh hl]; exact abs_integral_le_integral_abs

lemma cut_law {h : Cut → ℝ} (hh : Continuous h) :
    Tendsto (cuts h) atTop (𝓝 (∫ u, h u ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,g,hd,hg,he⟩ := approx_cyl hh (show 0 < ε/4 by positivity)
  have hi := hh.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hj := cyl_int hg hd
  have hp := (integral_distance hi hj).trans (integral_mono (hi.sub hj).abs (integrable_const _) he)
  rw [integral_const,probReal_univ,one_smul] at hp
  filter_upwards [eventually_gt_atTop 0, (Metric.tendsto_nhds.mp (hg.average hd)) (ε/4)
    (by positivity)] with X hx hl
  have hm : |cuts h X - cuts g X| ≤ ε/4 :=
    (mean_dist _ _ X).trans ((mean_mono (g := fun _ => ε/4) (fun _ _ => he _)).trans_eq
      (mean_const hx _))
  rw [Real.dist_eq] at hl ⊢
  rw [abs_le] at hp hm
  rw [abs_lt] at hl ⊢
  constructor <;> linarith

end Carries
