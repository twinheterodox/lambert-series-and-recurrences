module
public import Carries.BoundedCount

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {A : Set ℕ} {u : Cut}

lemma double_series {f : ℕ → ℝ} (hh : Summable f) : Summable fun j : ℕ => f (j/2) := by
  have he : HasSum (fun i : ℕ => f (2*i/2)) (∑' i, f i) := by simpa using hh.hasSum
  have ho : HasSum (fun i : ℕ => f ((2*i+1)/2)) (∑' i, f i) := by
    convert hh.hasSum using 1
    exact funext fun i => congrArg f (by omega)
  exact (HasSum.even_add_odd (f := fun j => f (j/2)) he ho).summable

def rare (A : Set ℕ) (i : ℕ) := over A (2^(i/2))
def terms (A : Set ℕ) (u : Cut) (i : ℕ) := q (i+1) * F A (u+↑(i+1:ℕ))
def R (A : Set ℕ) (u : Cut) := ∑' i, terms A u i

lemma R_meas (A) : Measurable (R A) :=
  Measurable.tsum fun i => measurable_const.mul
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((F_measurable A).comp (measurable_id.add_const (↑(i+1:ℕ):Cut))))

lemma Moderate.rare_sum (ha : Moderate A) : Summable fun i => μ.real (rare A i) :=
  double_series (f := fun i => μ.real (over A (2^i))) ha

lemma finitely_many {E : ℕ → Set Cut} (hm : ∀ i, MeasurableSet (E i))
    (hs : Summable fun i => μ.real (E i)) : ∀ᵐ u ∂μ, ∀ᶠ i in atTop, u ∉ E i := by
  let a := fun i => digit (E i)
  have he : Summable fun i => ∫ u, a i u ∂μ := by
    simp only [a,integral_digit (hm _)]
    exact hs
  have ht := (sum_charges (a := a) (fun _ _ => (digit_bound _ _).1)
    (fun i => integrable_digit (hm _)) he).1
  filter_upwards [ht] with u hu
  filter_upwards [hu.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i h hn
  simp [a,digit,hn] at h

lemma Moderate.eventually (ha : Moderate A) :
    ∀ᵐ u ∂μ, ∀ᶠ i in atTop, u+(↑(i+1:ℕ):Cut) ∉ rare A i := by
  apply finitely_many (E := fun i => (fun u : Cut => u+(↑(i+1:ℕ):Cut)) ⁻¹' rare A i)
  · exact fun i => (over_meas _ _).preimage (measurable_id.add_const _)
  simp only [Measure.real,measure_preimage_add_right]
  exact ha.rare_sum

lemma q_half {i r : ℕ} (h : r ≤ 2^(i/2)) : q (i+1)*r ≤ q (i/2) := by
  calc
    _ ≤ q (i+1) * 2^(i/2) := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (q_pos _).le
    _ = q (i+1-i/2) := by
      rw [mul_comm,← q_shift (i/2) (i+1-i/2),show i/2+(i+1-i/2) = i+1 by omega]
    _ ≤ _ := q_le (by omega)

lemma Moderate.converges (ha : Moderate A) : ∀ᵐ u ∂μ, Summable (terms A u) := by
  filter_upwards [ha.eventually] with u h
  apply Summable.of_norm_bounded_eventually (double_series q_sum.summable)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with i hi
  rw [terms,Real.norm_of_nonneg (mul_nonneg (q_pos _).le (Nat.cast_nonneg _))]
  exact q_half (le_of_not_gt fun h => hi (number_large h))

lemma tail_step (hu : Summable (terms A u)) :
    R A (u+1) = 2*R A u - F A (u+1) := by
  have he (i) : 2*terms A u (i+1) = terms A (u+1) i := by
    have hh : u+↑(i+1+1:ℕ) = u+1+↑(i+1:ℕ) := by push_cast; abel
    rw [terms,terms,hh,← mul_assoc,show 2*q (i+1+1) = q (i+1) by unfold q; rw [pow_succ]; ring]
  rw [R,R,hu.tsum_eq_zero_add,mul_add,← tsum_mul_left]
  simp_rw [he]
  simp only [terms,Nat.zero_add,Nat.cast_one,q,pow_one]
  linarith

end Carries
