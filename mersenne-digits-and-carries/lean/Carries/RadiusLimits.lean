module
public import Carries.BoundTest

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
variable {A : Set ℕ} {p : ℕ} {z : ℤ}

def partialRadius (A : Set ℕ) (p J : ℕ) (u : Cut) :=
  ρ (p * ∑ i ∈ range J, terms A u i)

lemma radius_cont (p : ℕ) : Continuous (fun t : ℝ => ρ (p*t)) :=
  (wrap_cont.comp (continuous_const.mul continuous_id)).norm

lemma FiniteCount.point (ha : FiniteCount A) :
    ∀ᵐ u ∂μ, ∀ i : ℕ, Tendsto (fun n => q (i+1) * number A n (u+↑(i+1:ℕ))) atTop
      (𝓝 (terms A u i)) := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [(measurePreserving_add_right μ (↑(i+1:ℕ):Cut)).quasiMeasurePreserving.ae
    ha] with u hu
  obtain ⟨M,h⟩ := (show (divisors A (u+↑(i+1:ℕ))).Finite from hu).bddAbove
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop M] with n hn
  have he : u+↑(i+1:ℕ) ∉ late A n := by
    rintro ⟨d,hd,hh⟩
    exact hh.not_ge ((h hd).trans hn)
  rw [terms,number_fixed he]

lemma FiniteCount.test_limit (ha : FiniteCount A) (p J) :
    Tendsto (fun n => ∫ u, testRadius A p J n u ∂μ) atTop
      (𝓝 (∫ u, partialRadius A p J u ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (cyl_int (test_cyl _ _ _ _) (Nat.factorial_pos n)).1) (integrable_const _)
  · intro n
    exact Eventually.of_forall fun u => by rw [testRadius,Real.norm_of_nonneg (rho_nonneg _)]; exact rho_one _
  filter_upwards [ha.point] with u hu
  exact ((radius_cont p).tendsto _).comp (tendsto_finsetSum (range J) (fun i _ => hu i))

lemma Moderate.partial_bound (ha : Moderate A) (hp : ∀ d ∈ A, 0 < d)
    (hz : (p:ℝ)*x A = z) (J) :
    (∫ u, partialRadius A p J u ∂μ) ≤ allowance p J + 68*rareRest A J := by
  have ht : Tendsto (fun n => allowance p J + 68*(J*μ.real (late A n)) +
        68*rareRest A J) atTop (𝓝 (allowance p J + 68*rareRest A J)) := by
    simpa only [mul_zero,add_zero] using ((((ha.finite.small.const_mul (J:ℝ)).const_mul 68).const_add
      (allowance p J)).add_const (68*rareRest A J))
  exact le_of_tendsto_of_tendsto' (ha.finite.test_limit p J) ht (ha.test_bound hp hz J)

lemma partial_meas (A p J) : Measurable (partialRadius A p J) := by
  apply (radius_cont p).measurable.comp
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((F_measurable A).comp (measurable_id.add_const (↑(i+1:ℕ):Cut))))

lemma Moderate.partial_limit (ha : Moderate A) (p : ℕ) :
    Tendsto (fun J => ∫ u, partialRadius A p J u ∂μ) atTop
      (𝓝 (∫ u, ρ (p*R A u) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun J => (partial_meas A p J).aestronglyMeasurable) (integrable_const _)
  · intro J
    exact Eventually.of_forall fun u => by rw [partialRadius,Real.norm_of_nonneg (rho_nonneg _)]; exact rho_one _
  filter_upwards [ha.converges] with u hu
  exact ((radius_cont p).tendsto _).comp hu.hasSum.tendsto_sum_nat

end Carries
