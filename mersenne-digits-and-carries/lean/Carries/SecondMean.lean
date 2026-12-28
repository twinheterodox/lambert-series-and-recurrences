module
public import Carries.Retain

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

def VisitBound (C : ℝ) := ∀ {D B : ℕ} {h : Cut → ℕ}, 0 < D → Val D h → (∀ u, h u ≤ B) →
  (∫ u, visits B h u ^ 2 ∂μ) ≤ moment C (∫ u, visits B h u ∂μ)

lemma moment_mono {C x y : ℝ} (hc : 0 ≤ C) (hx : 0 ≤ x) (h : x ≤ y) :
    moment C x ≤ moment C y := by
  have : 0 ≤ y := hx.trans h
  unfold moment
  gcongr

lemma compare_sq {f g : Cut → ℝ} {B : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hi : Integrable (fun u => f u^2) μ) (hj : Integrable (fun u => g u^2) μ)
    (ha : ∀ u, g u ≤ f u) (hb : ∀ u, f u ≤ B) :
    (∫ u, f u^2 ∂μ) - (∫ u, g u^2 ∂μ) ≤ (2*B)*((∫ u, f u ∂μ) - (∫ u, g u ∂μ)) := by
  rw [← integral_sub hi hj,← integral_sub hf hg,← integral_const_mul]
  refine integral_mono (hi.sub hj) ((hf.sub hg).const_mul _) fun u => ?_
  change f u^2 - g u^2 ≤ 2*B*(f u-g u)
  rw [sq_sub_sq]
  exact mul_le_mul_of_nonneg_right (by linarith [ha u,hb u]) (sub_nonneg.mpr (ha u))

theorem KMY.visit_bound (hk : KMY) : ∃ C : ℝ, 0 < C ∧ VisitBound C := by
  obtain ⟨C,hc,hk⟩ := hk
  refine ⟨C,hc,?_⟩
  intro D B h hd hh hb
  have ha := (hh.cyl hd).visits B
  apply le_of_forall_pos_le_add
  intro ε hε
  have ht := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (8*(B:ℝ)^2)
  rw [mul_zero] at ht
  obtain ⟨r,hr,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨g,hg,hu,hl,_⟩ := fresh hr (2*B)
  let E := D*(span g)*2
  have he : 1 < E := by have := Nat.mul_pos hd (span_pos hg); unfold E; omega
  have hp : 0 < E := by omega
  have hdv : D ∣ E := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hsv : span g ∣ E := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  let k := retain g h
  have hv : Val E k := hh.retain hdv hsv
  have ha' := (hv.cyl hp).visits B
  have hb' : ∀ u, k u ≤ B := fun u => (retain_le _ _ u).trans (hb u)
  have h1 : (∫ u, visits B k u ^ 2 ∂μ) ≤ moment C (∫ u, visits B k u ∂μ) := by
    rw [ha'.square.integral hp,ha'.integral hp]
    exact hk E E (radius E k) _ he hp (fun d _ _ => (retain_narrow hp hu hb).width hp d)
      fun _ _ _ hx hy => hv.cell hp hb' hx hy
  have h2 := visits_mono (h := h) (k := k) (retain_le g h) B
  have h3 := h1.trans (moment_mono hc.le
    (integral_nonneg fun u => (visits_bounds B k u).1)
    (integral_mono (cyl_int ha' hp) (cyl_int ha hd) h2))
  have h4 := compare_sq (cyl_int ha hd) (cyl_int ha' hp)
    (cyl_int ha.square hd) (cyl_int ha'.square hp) h2 (fun u => (visits_bounds B h u).2)
  rw [visit_mean (hh.cyl hd) hd hb,visit_mean (hv.cyl hp) hp hb'] at h4
  have h5 : (∫ u, (h u:ℝ) ∂μ) - (∫ u, (k u:ℝ) ∂μ) ≤ B*Real.exp (-r) :=
    (retain_loss hh hd hb hg).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg hl)) (by positivity))
  change 8*(B:ℝ)^2 * Real.exp (-r) < ε at hs
  linarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg B)]

end Carries
