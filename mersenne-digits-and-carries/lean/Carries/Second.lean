module
public import Carries.RadiusLimits

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory

lemma allowance_zero (p : ℕ) : Tendsto (allowance p) atTop (𝓝 0) := by
  have ht : Tendsto qRest atTop (𝓝 0) := tendsto_sum_nat_add (fun i => q (i/2))
  simpa only [add_zero,mul_zero] using! (q_zero.add ht).const_mul (p:ℝ)

lemma Moderate.integral {A : Set ℕ} (ha : Moderate A) (hp : ∀ d ∈ A, 0 < d)
    {p : ℕ} {z : ℤ} (hz : (p:ℝ)*x A = z) : ∀ᵐ u ∂μ, wrap (p*R A u) = 0 := by
  have ht : Tendsto (rareRest A) atTop (𝓝 0) := tendsto_sum_nat_add (fun i => μ.real (rare A i))
  have hl : Tendsto (fun J => allowance p J + 68*rareRest A J) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (allowance_zero p).add (ht.const_mul 68)
  have hu := le_of_tendsto_of_tendsto' (ha.partial_limit p) hl (ha.partial_bound hp hz)
  have hn : 0 ≤ fun u => ρ (p*R A u) := fun _ => rho_nonneg _
  have hm : Measurable (fun u => wrap (p*R A u)) :=
    wrap_cont.measurable.comp (measurable_const.mul (R_meas A))
  have he := (integral_eq_zero_iff_of_nonneg hn (phase_int hm)).mp
    (hu.antisymm (integral_nonneg hn))
  exact he.mono fun _ h => norm_eq_zero.mp h

/-- Theorem 2. For a rational subsum, arbitrarily many exponentially large
counts occur beyond each prescribed offset, on a set of density one. -/
theorem rational_huge (hk : KMY) (A : Set ℕ) (hi : A.Infinite) (hp : ∀ d ∈ A, 0 < d)
    (hr : ∃ r : ℚ, x A = r) : Huge A := by
  obtain ⟨r,hr⟩ := hr
  have he : (r.den:ℝ) * x A = r.num := by
    rw [hr,Rat.cast_def]
    have := r.den_pos
    field_simp
  apply huge_of_not_moderate hk
  intro ha
  exact ha.not_integral hi hp hk r.den_pos (ha.integral hp he)

end Carries
