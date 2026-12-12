module

public import WeightedLucas.Growth
public import WeightedLucas.Norm
public import LambertAlgebraic.Theorem

@[expose] public section
noncomputable section
namespace WeightedLucas
open IntermediateField AdjoinSimple Filter Finset
open LambertAlgebraic (emb_conj emb_ext Growth denominator norm_lower)

variable {z : ℂ}

theorem all_emb (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → ‖w‖ ≤ 1)
    (y : ℚ⟮z⟯) (hy : ℚ⟮z⟯.val y = Z z) (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) {r : ℝ} (hr : 1 < r) :
    Growth (fun K ↦ auxiliary K (σ (gen ℚ z)) (σ y)) ((115552/99225-5/6+6)*Real.log r) := by
  have hp : 0 < (115552/99225-5/6+6)*Real.log r := mul_pos (by norm_num) (Real.log_pos hr)
  by_cases h : σ (gen ℚ z) = z
  · have hs := emb_ext σ ℚ⟮z⟯.val h
    have he : σ y = Z z := hs.symm ▸ hy
    simp only [h,he]
    exact (small hz).weaken ((gain_neg hz).le.trans hp.le)
  exact disk_bound hr (hc _ (emb_conj σ) h) (σ y)

theorem shrinking_product {ι : Type*} [Fintype ι] (F : ι → ℕ → ℂ) (i : ι)
    {a : ℝ} (ha : a < 0) (hi : Growth (F i) a)
    (hf : ∀ j : ι, ∀ r : ℝ, 1 < r → Growth (F j) ((115552/99225-5/6+6)*Real.log r)) :
    ∀ᶠ K in atTop, ‖∏ j, F j K‖ < 1 := by
  classical
  let s := univ.erase i
  let n : ℝ := s.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let r := Real.exp (-a/(8*(n+1)))
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (div_pos (neg_pos.mpr ha) (by positivity))
  have hh := hi.mul (Growth.prod s F (fun j _ ↦ hf j r hr))
  have hneg : a + n*((115552/99225-5/6+6)*Real.log r) < 0 := by
    unfold r
    rw [Real.log_exp]
    field_simp
    nlinarith
  filter_upwards [hh.decays hneg] with K hK
  rw [← mul_prod_erase univ (fun j ↦ F j K) (mem_univ i)]
  exact hK

/-- The complex form of the simple-field exclusion. -/
theorem complex_exclusion (z : ℂ) (hi : IsIntegral ℤ z) (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → ‖w‖ ≤ 1) :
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
    simpa only [zero_add] using (Growth.power (d:ℂ)).mul (small hz)
  have hg (σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ) (r : ℝ) (hr : 1 < r) :
      Growth (F σ) ((115552/99225-5/6+6)*Real.log r) := by
    have he : F σ = fun K ↦ (d:ℂ)^K * auxiliary K (σ x) (σ y) :=
      funext (fun K ↦ embedding σ x y d K)
    rw [he]
    simpa only [zero_add] using (Growth.power (d:ℂ)).mul (all_emb hz hc y rfl σ hr)
  obtain ⟨K,hne,hl⟩ :=
    ((small_frequently hz).and_eventually (shrinking_product F ι (gain_neg hz) hι hg)).exists
  have hn : cleared x y d K ≠ 0 := by
    intro he
    have ht := embedding ι x y d K
    rw [he,map_zero] at ht
    exact mul_ne_zero (pow_ne_zero K (show (d:ℂ) ≠ 0 by exact_mod_cast hd)) hne ht.symm
  exact hl.not_ge (norm_lower (cleared_integral hx hy K) hn)

/-- Theorem 1. -/
theorem exclusion (b : ℝ) (hi : IsIntegral ℤ b) (hb : 1 < b)
    (hc : ∀ w : ℂ, IsConjRoot ℚ (b:ℂ) w → w ≠ (b:ℂ) → ‖w‖ ≤ 1) :
    beta b ∉ ℚ⟮b⟯ := by
  let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealHom.toRatAlgHom
  have ht : ℚ⟮b⟯ ≤ ℚ⟮(b:ℂ)⟯.comap f :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self ℚ (b:ℂ))
  have hz : 1 < ‖(b:ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos (show 0 < b by linarith)] using hb
  intro h
  apply complex_exclusion b (hi.map (f.restrictScalars ℤ)) hz hc
  rw [real_eq b hb]
  exact ht h

end WeightedLucas
