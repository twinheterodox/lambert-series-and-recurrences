module
public import Carries.Fibers
public import Carries.LevelMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {A : Set Cut} {D J L : ℕ} {f : Cut → ℝ} {C t : ℝ}

lemma exists_shift (hf : Cyl D f) (hd : 0 < D) (J : ℕ) :
    ∃ i : ℕ, (∫ u, f u * f (u+J*(i:Cut)) ∂μ) ≤ ∫ u, (proj D J f u)^2 ∂μ := by
  rw [← proj_cross hf hd J]
  let r := fun i : ℕ => ∫ u, f u * f (u+J*(i:Cut)) ∂μ
  have he : (∫ u, f u * proj D J f u ∂μ) = mean D r := by
    have hi (i : ℕ) : Integrable (fun u => f u * f (u+J*(i:Cut))) μ :=
      cyl_int (hf.times (hf.shift _)) hd
    unfold r mean
    rw [← integral_finsetSum (range D) fun i _ => hi i,← integral_div]
    simp only [proj,mean,← mul_sum,mul_div_assoc]
  rw [he]
  by_contra! hh
  have hl : ∑ _i ∈ range D, mean D r < ∑ i ∈ range D, r i :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') fun i _ => hh i
  rw [sum_const,card_range,nsmul_eq_mul,mean,mul_div_cancel₀ _ (by positivity)] at hl
  exact lt_irrefl _ hl

lemma proj_count (hd : 0 < D) (hj : J ∣ D) (ha : Val D (fun u => u ∈ A))
    (hs : ∀ u ∈ A, u+(J:Cut) ∉ A) :
    ∃ a : Cut → ℕ, Val D a ∧ (∀ u, 2*a u ≤ D) ∧
      ∀ u, (D:ℝ) * proj D J (digit A) u = a u := by
  let a := fun u : Cut => ((range D).filter (fun i : ℕ => u+J*(i:Cut) ∈ A)).card
  have he (u) : (D:ℝ)*proj D J (digit A) u = a u := by
    rw [proj,mean,mul_div_cancel₀ _ (by positivity)]
    simp [digit,a,sum_boole]
  refine ⟨a,?_,?_,he⟩
  · have hv' := (ha.digit.proj hd J).mul hj
    intro u v hh
    apply Nat.cast_injective (R := ℝ)
    rw [← he,← he,hv' hh]
  intro u
  have h := mul_le_mul_of_nonneg_left (proj_half (ha.digit.cyl hd) hd hs u) (Nat.cast_nonneg (α := ℝ) D)
  rw [mul_left_comm,he,mul_one] at h
  exact_mod_cast h

theorem VisitBound.resample (hc : VisitBound C) (hc' : 0 < C) (hd : 0 < D)
    (hj : J ∣ D) (ha : Val D (fun u => u ∈ A))
    (hs : ∀ u ∈ A, u+(J:Cut) ∉ A) (hl : Even L)
    (he : (∫ u, win L (digit A) u ∂μ) = t) :
    ∃ i : ℕ, (∫ u, win L (digit A) u * win L (digit A) (u+J*(i:Cut)) ∂μ) ≤ mixBound C t := by
  have hf := (ha.digit.cyl hd).win L
  obtain ⟨i,hi⟩ := exists_shift hf hd J
  rw [proj_win] at hi
  refine ⟨i,hi.trans ?_⟩
  obtain ⟨a,hv,hb,h⟩ := proj_count hd hj ha hs
  refine hc.levels hc' hd hd hl hv hb h ?_ ?_
  · rw [← he]
    exact integral_nonneg fun u => by rw [win_card]; positivity
  rw [← proj_win,proj_mean (cyl_int hf hd) hd,he]

end Carries
