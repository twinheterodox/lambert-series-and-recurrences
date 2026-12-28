module
public import Carries.GoodCut

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical
variable {A : Set ℕ} {E : ℕ → Set Cut} {j K X m : ℕ}

def flags (E : ℕ → Set Cut) (j K m : ℕ) :=
  ∑ i ∈ range K, flag (E (i+j)) (i+j+1) m

lemma flags_nn (E j K m) : 0 ≤ flags E j K m := sum_nonneg fun _ _ => flag_nn _ _ _

lemma flags_low (h : flags E j K m < 1) (i : ℕ) (hi : i < K) (hm : i+j < m) :
    (↑(m+(i+j+1):ℕ):Cut) ∉ E (i+j) := by
  intro hu
  have ht : flag (E (i+j)) (i+j+1) m ≤ flags E j K m :=
    single_le_sum (f := fun k => flag (E (k+j)) (k+j+1) m)
      (fun _ _ => flag_nn _ _ _) (mem_range.mpr hi)
  rw [flag,ite_eq_left (show i+j+1 ≤ m ∧ _ from ⟨hm,hu⟩)] at ht
  exact h.not_ge ht

lemma flags_mean (he : ∀ i, Upward (E i)) (hx : 0 < X) (j K) :
    weighted X (flags E j K) ≤ H X * (68 * ∑ i ∈ range K, μ.real (E (i+j))) := by
  simp only [weighted,flags,mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => weighted_flag (he (i+j)) hx _

def rareRest (A : Set ℕ) (J : ℕ) := ∑' i, μ.real (rare A (i+J))

lemma Moderate.mean_rare (ha : Moderate A) (hx : 0 < X) (J) :
    weighted X (flags (rare A) J X) ≤ H X * (68 * rareRest A J) := by
  apply (flags_mean (rare_up A) hx J X).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (((summable_nat_add_iff J).mpr ha.rare_sum).sum_le_tsum _ fun _ _ => measureReal_nonneg)
    (by norm_num)) (H_nn _)

lemma mean_late (A n) (hx : 0 < X) (J) :
    weighted X (flags (fun _ => late A n) 0 J) ≤ H X * (68 * (J*μ.real (late A n))) := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    flags_mean (E := fun _ => late A n) (fun _ => late_up A n) hx 0 J

def early (M m : ℕ) : ℝ := if m ≤ M then 1 else 0

lemma early_nn (M m) : 0 ≤ early M m := by unfold early; split <;> norm_num

lemma mean_early (X M) : weighted X (early M) ≤ H M := by
  rw [weighted,H_eq]
  simp only [early,mul_ite,mul_one,mul_zero,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
    (fun _ _ _ => by positivity)

lemma w_add (X : ℕ) (f g : ℕ → ℝ) :
    weighted X (fun m => f m + g m) = weighted X f + weighted X g := by
  simp only [weighted,mul_add,sum_add_distrib]

lemma w_const (X : ℕ) (r : ℝ) : weighted X (fun _ => r) = H X * r := by
  rw [weighted,H_eq,sum_mul]

end Carries
