module
public import Typical.Local

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

lemma branch_thin (g : ℝ → ℝ) :
    thin {t | AnalyticAt ℝ g t ∧ often t (g t)} := by
  let S := {t | AnalyticAt ℝ g t ∧ often t (g t)}
  let K := {t ∈ S | deriv g t = 0}
  have reg : thin {t ∈ S | deriv g t ≠ 0} := by
    apply thin_local
    rintro t ⟨⟨ht,_⟩,hn⟩
    obtain ⟨V,hv,c,_,hc,_,hm,_⟩ := local_bounds ht hn
    exact ⟨V,hv,(moving_thin hc hm).mono fun _ h => ⟨h.2,h.1.1.2⟩⟩
  have crit : thin K := by
    apply thin_local
    rintro t ⟨⟨ht,ho⟩,_⟩
    rcases ht.deriv.eventually_eq_zero_or_eventually_ne_zero with a|a
    · let V := {x | g x = g t ∧ 9*t/10 < x ∧ x < 11*t/10}
      have hx := ho.1.1
      have hv : V ∈ 𝓝 t := (flat ht a).and
        ((lt_mem_nhds (show 9*t/10 < t by linarith)).and
          (gt_mem_nhds (show t < 11*t/10 by linarith)))
      have h (x : ℝ) (ax : x ∈ V) (y : ℝ) (ay : y ∈ V) : 2*y ≤ 3*x := by
        linarith [ax.2.1,ay.2.2]
      refine ⟨V,hv,(fixed_thin ho.2.1.1 h).mono ?_⟩
      intro y hy
      exact ⟨hy.2,hy.2.1 ▸ hy.1.1.2⟩
    · let V := {x | x ∈ ({t} : Set ℝ)ᶜ → deriv g x ≠ 0}
      have hv : V ∈ 𝓝 t := eventually_nhdsWithin_iff.mp a
      have small : K ∩ V ⊆ {t} := fun x hx => by
        by_contra ne
        exact hx.2 ne hx.1.2
      have s : thin {t} := by simp [thin]
      exact ⟨V,hv,s.mono small⟩
  apply (thin_union crit reg).mono
  intro x hx
  by_cases h : deriv g x = 0
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr ⟨hx,h⟩

lemma scale_bad {t x : ℝ} (ht : t ∈ shifts) (hx : 0 < x)
    (ha : IsAlgebraic (fieldAt t) x) (hb : ¬ ∀ᶠ m in atTop, uniqueInfinite t (x*u m)) :
    ∃ y : ℝ, IsAlgebraic (fieldAt t) y ∧ often t y := by
  obtain ⟨k,hk⟩ := ((u_tends.const_mul x).eventually
    (ge_mem_nhds (show x * 0 < 1 by simp))).exists
  have hu : IsAlgebraic (fieldAt t) (u k) := by
    have h := isAlgebraic_algebraMap (A:=ℝ) (1/2^k : fieldAt t)
    rw [map_div₀,map_one,map_pow,map_ofNat] at h
    exact h
  refine ⟨x * u k,ha.mul hu,hits ht ⟨mul_pos hx (up k),hk⟩ ?_⟩
  intro h
  apply hb
  obtain ⟨M,hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (k+M)] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  rw [uadd,← mul_assoc]
  exact hm _ (by omega)

theorem exceptional_bound : dimH {t ∈ shifts | ¬success t} ≤ (↑(1/2:ℝ≥0):ℝ≥0∞) := by
  obtain ⟨G,hG,h⟩ := atlas
  apply thin_cover hG _ (fun g _ => branch_thin g)
  rintro t ⟨ht,hs⟩
  unfold success at hs
  push Not at hs
  obtain ⟨x,hx,ha,hb⟩ := hs
  obtain ⟨y,hy,ho⟩ := scale_bad ht hx ha (not_eventually.mpr hb)
  obtain ⟨g,hg,an,e,_⟩ := h t y hy
  change g t = y at e
  exact ⟨g,hg,an,by rwa [e]⟩

/-- Theorem 1(i), with one exceptional set for all algebraic targets. -/
theorem almost_every : ∀ᵐ t ∂volume, t ∈ shifts → success t := by
  rw [ae_iff]
  have a : dimH {t ∈ shifts | ¬success t} < (↑(1:ℝ≥0):ℝ≥0∞) :=
    lt_of_le_of_lt exceptional_bound (ENNReal.coe_lt_coe.mpr (by norm_num))
  have h := hausdorffMeasure_of_dimH_lt a
  simpa [hausdorffMeasure_real] using h

end Typical
