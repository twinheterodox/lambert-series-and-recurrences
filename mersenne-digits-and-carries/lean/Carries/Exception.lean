module
public import Carries.CarryStep

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal

variable {H t T : Cut → ℤ} {s L : ℕ} {u : Cut}

lemma high_meas (hh : Measurable H) (s) : MeasurableSet (high H s) :=
  hh (Set.to_countable {z : ℤ | (2:ℤ)^s ≤ 2*|z|}).measurableSet

lemma high_tail (hh : Measurable H) : Tendsto (fun s => μ.real (high H s)) atTop (𝓝 0) := by
  have hm : Antitone (high H) := fun i j hij _ hu =>
    le_trans (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hij) hu
  have hz : (⋂ s, high H s) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*|H u|) (by norm_num : (1:ℤ) < 2)
    exact hn.not_ge (Set.mem_iInter.mp hu n)
  have ht := tendsto_measure_iInter_atTop (fun i => (high_meas hh i).nullMeasurableSet) hm
    ⟨0,measure_ne_top μ _⟩
  rw [hz,measure_empty] at ht
  simpa [Measure.real,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

def disagree {α : Type*} (f g : Cut → α) := {u | f u ≠ g u}

lemma disagree_meas (ht : Measurable t) (hT : Measurable T) :
    MeasurableSet (disagree t T) := (measurableSet_eq_fun ht hT).compl

def noise (H t T : Cut → ℤ) (s : ℕ) (u : Cut) :=
  win (8*s) (digit (disagree t T)) u +
    digit (high H s) (u+s) + digit (high H s) (u+↑(8*s:ℕ))

lemma noise_nn (H t T s u) : 0 ≤ noise H t T s u :=
  add_nonneg (add_nonneg (win_nn _ _ _) (digit_bound _ _).1) (digit_bound _ _).1

lemma quiet (h : noise H t T s u < 1) :
    u+s ∉ high H s ∧ u+↑(8*s:ℕ) ∉ high H s ∧
    ∀ j < 8*s, t (u+↑(j+1:ℕ)) = T (u+↑(j+1:ℕ)) := by
  have h1 := win_nn (8*s) (disagree t T) u
  have h2 := (digit_bound (high H s) (u+s)).1
  have h3 := (digit_bound (high H s) (u+↑(8*s:ℕ))).1
  unfold noise at h
  refine ⟨fun ha => ?_,fun ha => ?_,fun j hj => ?_⟩
  · have : digit (high H s) (u+s) = 1 := ite_eq_left ha
    linarith
  · have : digit (high H s) (u+↑(8*s:ℕ)) = 1 := ite_eq_left ha
    linarith
  by_contra he
  have hv : u+↑(j+1:ℕ) ∈ disagree t T := he
  linarith [win_one hj hv]

lemma win_int {f : Cut → ℝ} (hf : Integrable f μ) (L) : Integrable (win L f) μ :=
  integrable_finsetSum _ fun i _ =>
    (measurePreserving_add_right μ (↑(i+1:ℕ):Cut)).integrable_comp_of_integrable hf

def sumPair (f g : Cut → ℝ) : Cut → ℝ := fun u => f u + g u

lemma pair_mean {f g : Cut → ℝ} {a b : ℝ}
    (hf : Integrable f μ ∧ (∫ u, f u ∂μ) = a)
    (hg : Integrable g μ ∧ (∫ u, g u ∂μ) = b) :
    Integrable (sumPair f g) μ ∧ (∫ u, sumPair f g u ∂μ) = a+b := by
  refine ⟨hf.1.add hg.1,?_⟩
  unfold sumPair
  rw [integral_add hf.1 hg.1,hf.2,hg.2]

lemma shift_mean_aux {f : Cut → ℝ} (hf : Integrable f μ) (v : Cut) :
    Integrable (fun u => f (u+v)) μ ∧ (∫ u, f (u+v) ∂μ) = ∫ u, f u ∂μ := by
  constructor
  · exact (measurePreserving_add_right μ v).integrable_comp_of_integrable hf
  exact integral_add_right_eq_self f v

lemma shift_mean {A : Set Cut} (ha : MeasurableSet A) (v : Cut) :
    Integrable (fun u => digit A (u+v)) μ ∧ (∫ u, digit A (u+v) ∂μ) = μ.real A := by
  rw [← integral_digit ha]
  exact shift_mean_aux (integrable_digit ha) v

lemma digit_win_mean {A : Set Cut} (ha : MeasurableSet A) (L : ℕ) :
    Integrable (win L (digit A)) μ ∧ (∫ u, win L (digit A) u ∂μ) = L*μ.real A :=
  ⟨win_int (integrable_digit ha) L, by rw [win_mean (integrable_digit ha),integral_digit ha]⟩

lemma noise_mean (hh : Measurable H) (ht : Measurable t) (hT : Measurable T) (s : ℕ) :
    Integrable (noise H t T s) μ ∧
    (∫ u, noise H t T s u ∂μ) = 8*s*μ.real (disagree t T) + 2*μ.real (high H s) := by
  have he := pair_mean (pair_mean (digit_win_mean (disagree_meas ht hT) (8*s))
    (shift_mean (high_meas hh s) s)) (shift_mean (high_meas hh s) ↑(8*s:ℕ))
  rw [show (8:ℝ)*s = ((8*s:ℕ):ℝ) by push_cast; rfl,two_mul,← add_assoc]
  exact he

end Carries
