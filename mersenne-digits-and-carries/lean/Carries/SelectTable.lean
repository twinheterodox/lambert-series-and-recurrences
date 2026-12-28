module
public import Carries.ApproxPeriod

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {M D K : ℕ} {t T : Cut → ℤ}

theorem Stable.fixed (hs : Stable T K) (ht : Valued T) (w : Cut) :
    moved T (K.factorial*w) = 0 := by
  have hn : 0 ≤ moved T (K.factorial*w) := measureReal_nonneg
  by_contra h
  let ε := moved T (K.factorial*w)
  have hp : 0 < ε := lt_of_le_of_ne hn (Ne.symm h)
  obtain ⟨D,hd,g,hg,h1⟩ := ht (ε/8) (by positivity)
  obtain ⟨z,hz,h2⟩ := hs.period ht hd w (ε/2) (by positivity)
  have h3 : ε ≤ 4*mistake g T + moved T z :=
    moved_rep (hg.cyl hd) (fun h => (hz h).symm)
  linarith

lemma mean_integral {F : ℕ → Cut → ℝ} (D : ℕ) (hi : ∀ i, Integrable (F i) μ) :
    mean D (fun i => ∫ u, F i u ∂μ) = ∫ u, mean D (fun i => F i u) ∂μ := by
  unfold mean
  rw [integral_div,integral_finsetSum _ fun i _ => hi i]

lemma mistake_int {t g : Cut → ℤ} (ht : Measurable t) (hg : Measurable g) :
    Integrable (digit (disagree t g)) μ ∧
    (∫ u, digit (disagree t g) u ∂μ) = mistake t g :=
  ⟨integrable_digit (disagree_meas ht hg),integral_digit (disagree_meas ht hg)⟩

lemma select_table (hm : 0 < M) (hd : 0 < D) (ht : Val D t)
    (hf : ∀ w : Cut, moved T (M*w) = 0) :
    ∃ g, Val M g ∧ mistake g T ≤ 3 * mistake t T := by
  let f := fun (i : ℕ) (u : Cut) => t (u+M*(i:Cut))
  let g := fun (i : ℕ) (u : Cut) => t (↑(part M hm u)+M*(i:Cut))
  have hg (i) : Val M (g i) :=
    fun _ _ he => congrArg (fun a : ℕ => t (a+M*(i:Cut))) (part_val hm he)
  let R := fun (i : ℕ) => digit (disagree (f i) t)
  let S := fun (i : ℕ) => digit (disagree (g i) t)
  have hc := ht.cyl hd
  have ht' := (hc.cont hd).measurable
  have hi (i) := mistake_int (t := f i) ((hc.shift _).cont hd).measurable ht'
  have hj (i) := mistake_int (((hg i).cyl hm).cont hm).measurable ht'
  have he (u) : mean D (fun i => S i u) = mean D (fun i => R i u) := by
    let y := digit {v | t v ≠ t u}
    have hy : Val D y := by
      apply Val.digit
      intro x z h
      simp only [Set.mem_ofPred_eq,ht h]
    exact ((hy.proj hd M).at_part hm u).symm
  have hh : mean D (fun i => mistake (g i) t) = mean D (fun i => mistake (f i) t) := by
    have h1 (i) : mistake (g i) t = ∫ u, S i u ∂μ := (hj i).2.symm
    have h2 (i) : mistake (f i) t = ∫ u, R i u ∂μ := (hi i).2.symm
    simp_rw [h1,h2]
    rw [mean_integral D (F := S) (fun i => (hj i).1),mean_integral D (F := R) (fun i => (hi i).1)]
    exact integral_congr_ae (Eventually.of_forall he)
  have hb : mean D (fun i => mistake (g i) t) ≤ 2*mistake t T := by
    rw [hh,← mean_const hd (2*mistake t T)]
    refine mean_mono fun i _ => ?_
    have h := moved_compare t T (M*(i:Cut))
    rw [hf,mistake_symm T t,add_zero] at h
    exact h
  by_contra! hn
  have hl : ∑ _i ∈ range D, 2*mistake t T < ∑ i ∈ range D, mistake (g i) t := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') fun i _ => ?_
    linarith [hn (g i) (hg i),mistake_tri (g i) t T]
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hl
  exact hl.not_ge ((div_le_iff₀ (by positivity : 0 < (D:ℝ))).mp hb)

end Carries
