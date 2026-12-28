module
public import Carries.Charges

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory

def ray (f : Cut → ℝ) (u : Cut) (j : ℕ) := wrap (q (j+1)*f (u+(↑(j+1:ℕ))))

variable {f g : Cut → ℝ}

lemma shift_charges (a : ℕ → Cut → ℝ) (w : ℕ → Cut)
    (hp : ∀ j u, 0 ≤ a j u) (hm : ∀ j, Measurable (a j))
    (hs : ∀ u, Summable fun j => a j u)
    (hc : Integrable (fun u => ∑' j, a j u) μ) :
    (∀ᵐ u ∂μ, Summable fun j => a j (u+w j)) ∧
    Integrable (fun u => ∑' j, a j (u+w j)) μ ∧
    (∫ u, ∑' j, a j (u+w j) ∂μ) = ∫ u, ∑' j, a j u ∂μ := by
  have hb (s : Finset ℕ) u : ∑ j ∈ s, a j u ≤ ∑' j, a j u :=
    (hs u).sum_le_tsum s (fun i _ => hp i u)
  have hi (j) : Integrable (a j) μ := by
    refine hc.mono' (hm j).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (hp _ _)]
    simpa using hb {j} u
  have ht : Summable fun j => ∫ u, a j u ∂μ := by
    apply summable_of_sum_le (c := ∫ u, ∑' j, a j u ∂μ) (fun j => integral_nonneg (hp j))
    intro s
    rw [← integral_finsetSum s fun j _ => hi j]
    exact integral_mono (integrable_finsetSum s fun j _ => hi j) hc (hb s)
  have he (j) : (∫ u, a j (u+w j) ∂μ) = ∫ u, a j u ∂μ :=
    integral_add_right_eq_self (a j) (w j)
  have hh := sum_charges (a := fun j u => a j (u+w j)) (fun j _ => hp j _)
    (fun j => (measurePreserving_add_right μ (w j)).integrable_comp_of_integrable (hi j))
    (by simp_rw [he]; exact ht)
  refine ⟨hh.1,hh.2.1,?_⟩
  have hr := hh.2.2
  simp_rw [he] at hr
  exact hr.unique (sum_charges hp hi ht).2.2

lemma stationary (hf : Measurable f) (hc : Integrable (fun u => cost (f u)) μ) :
    (∀ᵐ u ∂μ, Summable fun j => ‖ray f u j‖) ∧
    Integrable (fun u => ∑' j, ‖ray f u j‖) μ ∧
    (∫ u, ∑' j, ‖ray f u j‖ ∂μ) = ∫ u, cost (f u) ∂μ := by
  simp only [ray,← show ∀ x, ρ x = ‖wrap x‖ from fun _ => rfl,cost]
  exact shift_charges (fun j u => ρ (q (j+1) * f u)) (fun j => ↑(j+1:ℕ))
    (fun _ _ => rho_nonneg _)
    (fun _ => (wrap_cont.measurable.comp (measurable_const.mul hf)).norm)
    (fun _ => cost_series _) hc

lemma turn_sum (hf : Continuous f) (u) : HasSum (ray f u) (turn f u) := by
  let w : ℝ →+ Phase := { toFun := wrap, map_zero' := wrap_zero, map_add' := wrap_add }
  have hm : Continuous (forward f) := hf.comp (continuous_id.add continuous_const)
  have he : ray f u = w ∘ (fun j : ℕ => q (j+1)*forward f (u+j)) := by
    funext j; simp only [ray,Function.comp_apply,forward,Nat.cast_add_one,add_assoc]; rfl
  rw [he]
  exact (binary_sum hm u).hasSum.map w wrap_cont

lemma turn_gap {d} (hf : Cyl d f) (hg : Cyl d g) (hd : 0 < d) :
    gap (turn f) (turn g) ≤ ∫ u, cost (f u-g u) ∂μ := by
  have h : Cyl d (fun u => f u - g u) := fun _ _ he => congrArg₂ (· - ·) (hf he) (hg he)
  have hi : Cyl d (fun u => cost (f u - g u)) := fun _ _ he => congrArg cost (h he)
  obtain ⟨ha,hb,hc⟩ := stationary (h.cont hd).measurable (cyl_int hi hd)
  have hj : Cyl d (fun u => ‖turn f u - turn g u‖) := by
    intro u v he
    exact congrArg norm (congrArg₂ (· - ·) (congrArg wrap ((hf.shift 1).binary he))
      (congrArg wrap ((hg.shift 1).binary he)))
  rw [← hc]
  refine integral_mono_ae (cyl_int hj hd) hb ?_
  filter_upwards [ha] with u hu
  refine ((turn_sum (hf.cont hd) u).sub (turn_sum (hg.cont hd) u)).norm_le_of_bounded hu.hasSum
    (fun j => ?_)
  simp only [ray,mul_sub,wrap_sub,le_refl]

end Carries
