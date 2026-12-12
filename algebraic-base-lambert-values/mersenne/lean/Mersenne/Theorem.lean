module

public import Mersenne.Conjugates
public import Mersenne.Norm

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
variable [QZeta3.Mix.Weights]
open IntermediateField AdjoinSimple Filter Finset
open scoped ComplexConjugate
open LambertAlgebraic (Growth denominator norm_lower)
open LambertAlgebraic.Growth

theorem shrinking_product {ι : Type*} [Fintype ι] (F : ι → ℕ → ℂ) (i : ι)
    {a : ℝ} (ha : a < 0) (hi : Growth (F i) a)
    (hf : ∀ j : ι, ∀ r : ℝ, 1 < r → Growth (F j) ((52/100-5/12+3)*Real.log r)) :
    ∀ᶠ K in atTop, ‖∏ j, F j K‖ < 1 := by
  classical
  let s := univ.erase i
  let n : ℝ := s.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let r := Real.exp (-a/(4*(n+1)))
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (div_pos (neg_pos.mpr ha) (by positivity))
  have hh := hi.mul (LambertAlgebraic.Growth.prod s F (fun j _ ↦ hf j r hr))
  have hneg : a + n*((52/100-5/12+3)*Real.log r) < 0 := by
    unfold r
    rw [Real.log_exp]
    field_simp
    nlinarith
  filter_upwards [hh.decays hneg] with K hK
  rw [← mul_prod_erase univ (fun j ↦ F j K) (mem_univ i)]
  exact hK

/-- Theorem 1.2. The series belongs to no such simple extension. -/
theorem exclusion (z : ℂ) (ha : Active z) (hi : IsIntegral ℤ z) (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → w ≠ conj z → ‖w‖ ≤ 1) :
    Z z ∉ ℚ⟮z⟯ := by
  intro h
  let _ : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional (show IsIntegral ℚ z from hi.tower_top)
  let x := gen ℚ z
  let y : ℚ⟮z⟯ := ⟨Z z,h⟩
  let ι := ℚ⟮z⟯.val
  have hx : IsIntegral ℤ x :=
    (isIntegral_algHom_iff (ι.restrictScalars ℤ) (ι.restrictScalars ℤ).injective).mp hi
  obtain ⟨d,hd,hy⟩ := denominator y
  let F := fun (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) (K : ℕ) ↦ σ (cleared x y d K)
  have hι : Growth (F ι) (gain z) := by
    have he : F ι = fun K ↦ (d:ℂ)^K * auxiliary K z (Z z) :=
      funext (fun K ↦ embedding ι x y d K)
    rw [he]
    simpa only [zero_add] using (LambertAlgebraic.Growth.power (d:ℂ)).mul (small hz)
  have hg (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) (r : ℝ) (hr : 1 < r) :
      Growth (F σ) ((52/100-5/12+3)*Real.log r) := by
    have he : F σ = fun K ↦ (d:ℂ)^K * auxiliary K (σ x) (σ y) :=
      funext (fun K ↦ embedding σ x y d K)
    rw [he]
    simpa only [zero_add] using (LambertAlgebraic.Growth.power (d:ℂ)).mul (all_emb hz hc y rfl σ hr)
  obtain ⟨K,hne,hl⟩ :=
    ((small_frequently hz ha).and_eventually (shrinking_product F ι (gain_neg hz) hι hg)).exists
  have hn : cleared x y d K ≠ 0 := by
    intro he
    have ht := embedding ι x y d K
    rw [he,map_zero] at ht
    exact mul_ne_zero (pow_ne_zero K (show (d:ℂ) ≠ 0 by exact_mod_cast hd)) hne ht.symm
  exact hl.not_ge (norm_lower (cleared_integral hx hy K) hn)

end Mersenne
