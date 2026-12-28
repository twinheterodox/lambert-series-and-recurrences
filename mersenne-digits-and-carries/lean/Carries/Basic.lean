module
public import Carries.Definitions
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.NumberTheory.Divisors

@[expose] public section
noncomputable section
namespace Carries
open Filter Topology Finset
open scoped Classical

def value (s : Finset ℕ) := ∑ d ∈ s, weight d

variable {d m n : ℕ} {s t : Finset ℕ} {A : Set ℕ}

theorem q_pos (n) : 0 < q n := by unfold q; positivity

theorem q_le (h : m ≤ n) : q n ≤ q m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem q_eq (n) : q n = 1/2^n := by simp [q]

theorem q_zero : Tendsto q atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem weight_nonneg (d) : 0 ≤ weight d :=
  div_nonneg zero_le_one (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

theorem weight_pos (hd : 0 < d) : 0 < weight d :=
  one_div_pos.mpr (sub_pos.mpr (one_lt_pow₀ (by norm_num) hd.ne'))

theorem weight_le (d) : weight d ≤ 2 * q d := by
  by_cases h : d = 0
  · simp [h, weight, q]
  have hd : (2:ℝ) ≤ 2^d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ d by omega)
  unfold weight
  rw [q_eq, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

theorem q_sum : HasSum q 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  · rfl
  · norm_num

theorem weights : Summable weight :=
  Summable.of_nonneg_of_le weight_nonneg weight_le (q_sum.summable.mul_left 2)

theorem finite_value (s : Finset ℕ) : x s = value s := by
  rw [x, tsum_eq_sum (s := s) (fun i hi => Set.indicator_of_notMem hi _)]
  exact sum_congr rfl fun i hi => Set.indicator_of_mem hi _

theorem value_le (hs : ↑s ⊆ A) : value s ≤ x A := by
  rw [← finite_value]
  apply (weights.indicator (↑s : Set ℕ)).tsum_le_tsum _ (weights.indicator A)
  intro i
  simp only [Set.indicator]
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (hs h)).elim
  · exact weight_nonneg i
  · exact le_rfl

theorem value_lt (hst : s ⊆ t) (h : ↑t ⊆ A) (hd : d ∈ t) (hn : d ∉ s)
    (hp : 0 < d) : value s < x A := by
  apply lt_of_lt_of_le _ (value_le h)
  have ha : insert d s ⊆ t := insert_subset hd hst
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => weight_nonneg i))
  rw [sum_insert hn]
  exact lt_add_of_pos_left _ (weight_pos hp)

theorem tail_bound (h : ∀ i ∈ range n, i ∈ A → i ∈ s) :
    x A ≤ value s + 4 * q n := by
  rw [x, ← (weights.indicator A).sum_add_tsum_nat_add n]
  apply add_le_add
  · simp only [Set.indicator, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => (h i (mem_filter.mp hi).1
      (mem_filter.mp hi).2)) (fun i _ _ => weight_nonneg i)
  · have hh := (q_sum.mul_right (2 * q n))
    apply le_trans _ (show 2 * (2*q n) ≤ 4 * q n by linarith)
    rw [← hh.tsum_eq]
    apply ((summable_nat_add_iff _).mpr (weights.indicator A)).tsum_le_tsum _ hh.summable
    intro i
    have hi := weight_le (i+n)
    rw [q, pow_add] at hi
    rw [show q i * (2 * q n) = 2 * ((1/2:ℝ)^i * (1/2:ℝ)^n) by unfold q; ring]
    by_cases ht : i + n ∈ A
    · rwa [Set.indicator_of_mem ht]
    rw [Set.indicator_of_notMem ht]
    positivity

end Carries
