module
public import Carries.GraphTest
public import Carries.Thin

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

variable {Z : Cut → Phase} {E : Set ℕ}

theorem Family.joint_limit (a : Family Z E) (hz : Measurable Z) : joint (x a.A) Z := by
  intro f hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/8 := by positivity
  obtain ⟨M,hm,h⟩ := test_control hf he
  have ha := (a.bill_zero.const_mul 3).const_mul M
  have hb := a.errors.tendsto_atTop_zero.const_mul M
  have hc := (residue_zero.add (q_zero.const_mul 4)).const_mul M
  simp only [mul_zero,add_zero] at ha hb hc
  obtain ⟨i,hi,hj⟩ := ((ha.eventually (gt_mem_nhds he)).and (hb.eventually (gt_mem_nhds he))).exists
  have hp := (a.positive i).span_pos
  have ho := (size_span _).orbit hp
  have hg := ho.1.cont hp
  have hl := cut_law (hf.comp (continuous_id.prodMk hg) :
    Continuous (fun u => f (u,phase (a.S i) u)))
  filter_upwards [eventually_gt_atTop 0,hc.eventually (gt_mem_nhds he),
    Metric.tendsto_nhds.mp hl (ε/8) he] with X hx ht hu
  have h1 := h.ordinary ho hx (x a.A)
  have h2 := h.random hf hg.measurable hz
  have h3 := mul_le_mul_of_nonneg_left (a.ordinary_gap hx i) hm
  rw [Real.dist_eq,abs_lt] at hu ⊢
  rw [abs_le] at h1 h2
  simp only [Function.comp_def] at hu
  constructor <;> linarith

/-- Theorem 3. The ordinary-cut assertion tests every continuous real
function on the full compact product. The series starts at distance one. -/
theorem realize_phase (Z : Cut → Phase) (E : Set ℕ) (hz : Factor Z) (he : FiniteCount E) :
    ∃ A : Set ℕ, (∀ d ∈ A, 0 < d) ∧ A.Infinite ∧ Disjoint A E ∧ thin A ∧
      Liouville (x A) ∧ FiniteCount A ∧ Integrable (fun u => cost (F A u)) μ ∧
      (∀ᵐ u ∂μ, Summable (fun j => ‖observed A u j‖) ∧ HasSum (observed A u) (Z u)) ∧
      joint (x A) Z := by
  obtain ⟨a⟩ := family_exists hz he
  exact ⟨a.A,fun _ => a.pos,a.tower.infinite,a.avoids,a.density,a.tower.liouville,a.finite,
    a.integrable,a.realization hz.1,a.joint_limit hz.1⟩

end Carries
