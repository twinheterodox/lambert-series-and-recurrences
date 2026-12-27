module
public import Typical.Separate

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Classical

def size (C : ℝ) (i : Index) := C * (u i.1 * u i.2.1 ^ 2)
def thin (s : Set ℝ) := dimH s ≤ ((↑(1/2:ℝ≥0)):ℝ≥0∞)

lemma size_nn {C : ℝ} (hc : 0 ≤ C) (i : Index) : 0 ≤ size C i :=
  mul_nonneg hc (mul_nonneg (up _).le (sq_nonneg _))

lemma price {d C : ℝ} (hd : 1/2 < d) (hc : 0 ≤ C) :
    Summable (fun i => size C i ^ d) := by
  have h (n : ℕ) : u n ^ d = ((1/2:ℝ)^d)^n := by
    rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num)]
    simp [u]
  let a := (1/2:ℝ)^d
  have ha : 0 < a := by unfold a; positivity
  have hb : a ^ 2 < 1/2 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by norm_num)]
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x:=(1/2:ℝ)) (by norm_num)
      (by norm_num) (show 1 < d * (↑(2:ℕ):ℝ) by norm_num; linarith)
  have sm := summable_geometric_of_lt_one ha.le (by nlinarith)
  have sl : Summable (fun l : Label => (a^2)^l.1) := by
    apply (summable_sigma_of_nonneg (by intro; positivity)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    apply (summable_geometric_of_lt_one (by positivity : 0 ≤ 2 * a^2) (by linarith)).congr
    intro k
    simp [tsum_fintype,mul_pow]
  apply ((sm.mul_of_nonneg sl (fun _ => by positivity)
    (fun _ => by positivity)).mul_left (C^d)).congr
  intro i
  rw [size,Real.mul_rpow hc (mul_nonneg (up _).le (sq_nonneg _)),
    Real.mul_rpow (up _).le (sq_nonneg _),← Real.rpow_natCast_mul (up _).le,
    mul_comm (↑(2:ℕ):ℝ),Real.rpow_mul_natCast (up _).le,h,h,pow_right_comm _ i.2.1 2]

theorem cover_thin {S : Set ℝ} (E : Index → Set ℝ) {C : ℝ} (hc : 0 ≤ C)
    (cover : ∀ t ∈ S, ∃ᶠ i in cofinite, t ∈ E i)
    (bound : ∀ i, ∀ x ∈ E i, ∀ y ∈ E i, |x-y| ≤ size C i) : thin S := by
  have h : Summable (size C) := by simpa using price (by norm_num : (1:ℝ)/2 < 1) hc
  let U (n : ℕ) (i : Index) := if size C i ≤ u n then E i else ∅
  have cov (n : ℕ) : S ⊆ ⋃ i, U n i := by
    intro t ht
    obtain ⟨i,hi,he⟩ := ((cover t ht).and_eventually
      (h.tendsto_cofinite_zero.eventually (ge_mem_nhds (up n)))).exists
    exact Set.mem_iUnion.mpr ⟨i,by simpa [U,show size C i ≤ u n from he]⟩
  have diam (n : ℕ) (i : Index) :
      Metric.ediam (U n i) ≤ ENNReal.ofReal (size C i) ∧
      Metric.ediam (U n i) ≤ ENNReal.ofReal (u n) := by
    unfold U
    split
    · have b : Metric.ediam (E i) ≤ ENNReal.ofReal (size C i) := by
        apply Metric.ediam_le_iff.mpr
        intro x hx y hy
        rw [edist_dist,Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (bound i x hx y hy)
      exact ⟨b,b.trans (ENNReal.ofReal_le_ofReal ‹_›)⟩
    · simp
  apply dimH_le
  intro d hd
  by_contra! bad
  have d1 : (1:ℝ)/2 < d := by exact_mod_cast (ENNReal.coe_lt_coe.mp bad)
  have a := price d1 hc
  have v := hausdorffMeasure_le_liminf_tsum (ι:=fun _ : ℕ => Index) d S
    (fun n => ENNReal.ofReal (u n)) (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp u_tends) U
    (Eventually.of_forall (fun n i => (diam n i).2)) (Eventually.of_forall cov)
  apply (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (v.trans
    (show _ ≤ ENNReal.ofReal (∑' i, size C i ^ (d:ℝ)) from ?_))) hd
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (size_nn hc i) _) a]
  refine liminf_le_of_frequently_le ?_
  apply Frequently.of_forall
  intro n
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (size_nn hc i) d.coe_nonneg]
  exact ENNReal.rpow_le_rpow (diam n i).1 d.coe_nonneg

end Typical
