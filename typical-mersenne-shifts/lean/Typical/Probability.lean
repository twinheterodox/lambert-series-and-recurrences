module
public import Typical.Dominated

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def innerTrial (S : Set ℕ) (m : ℕ) (i : Index) : Set ℝ :=
  if i.1 ∈ S then inside m i else ∅

variable (S : Set ℕ)

lemma inner_limit (i : Index) :
    Tendsto (fun m => volume.real (innerTrial S m i) / u m ^ 2) atTop
      (𝓝 (bill S i)) := by
  by_cases h : i.1 ∈ S
  · simp only [innerTrial,inside,bill,weight,ite_eq_left h]
    apply (((slice_limit i.2).comp (tendsto_add_atTop_nat i.1)).const_mul (u i.1 ^ 2)).congr'
    filter_upwards with m
    simp only [Function.comp_apply,uadd m i.1]
    have a := up m
    have b := up i.1
    field_simp
  · simp [innerTrial,bill,weight,h]

lemma lower_sum (s : Finset Index) :
    ∀ᶠ m in atTop, (∑ i ∈ s, volume.real (innerTrial S m i) / u m ^ 2) ≤
      volume.real (trial S m) / u m ^ 2 := by
  have a : ∀ᶠ m in atTop, ∀ i ∈ s, innerTrial S m i ⊆ selectedEvent S m i := by
    apply (eventually_all_finset s).mpr
    intro i _
    filter_upwards [(tendsto_add_atTop_nat i.1).eventually (slice_sub i.2)] with m hm
    unfold innerTrial selectedEvent
    split
    · exact hm
    · exact Set.Subset.rfl
  filter_upwards [a,finite_apart s,eventually_ge_atTop 5] with m h d hm
  have sub (i : Index) : innerTrial S m i ⊆ inside m i := by
    unfold innerTrial
    split
    · exact Set.Subset.rfl
    · exact Set.empty_subset _
  have hd : Set.PairwiseDisjoint (↑s) (innerTrial S m) :=
    fun i hi j hj hij => (d hi hj hij).mono (sub i) (sub j)
  have meas (i : Index) (_ : i ∈ s) : MeasurableSet (innerTrial S m i) := by
    unfold innerTrial
    split
    · exact slice_meas _ _
    · exact MeasurableSet.empty
  have hf (i : Index) (_ : i ∈ s) : volume (innerTrial S m i) ≠ ⊤ :=
    ne_top_of_le_ne_top (slice_fin _ _) (measure_mono (sub i))
  rw [← sum_div,← measureReal_biUnion_finset hd meas hf]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply measureReal_mono _ (finite_sub (trial_sub S m))
  rw [trial_eq S hm]
  exact Set.iUnion₂_subset fun i hi => (h i hi).trans (Set.subset_iUnion _ i)

lemma total_limit :
    Tendsto (fun m => volume.real (trial S m) / u m ^ 2) atTop
      (𝓝 ((∑' j, weight S j) * ∑' l, amount l)) := by
  have a : (∑' i, bill S i) = (∑' j, weight S j) * ∑' l, amount l := by
    rw [(bill_sum S).tsum_prod,← tsum_mul_right]
    exact tsum_congr fun j => (show (∑' l, weight S j * amount l) = _ from tsum_mul_left)
  rw [← a]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨s,hs⟩ := ((bill_sum S).hasSum.eventually (lt_mem_nhds hx)).exists
    have h : Tendsto (fun m => ∑ i ∈ s, volume.real (innerTrial S m i) / u m ^ 2)
        atTop (𝓝 (∑ i ∈ s, bill S i)) :=
      tendsto_finsetSum s (fun i _ => inner_limit S i)
    filter_upwards [h.eventually (lt_mem_nhds hs),lower_sum S s] with m h₁ h₂
    exact lt_of_lt_of_le h₁ h₂
  · intro x hx
    filter_upwards [(estimate_limit S).eventually (gt_mem_nhds hx),eventually_ge_atTop 5]
      with m h hm
    exact lt_of_le_of_lt (upper_sum S hm) h

lemma prob_limit :
    Tendsto (fun m => (4:ℝ)^m * prob (trial S m)) atTop
      (𝓝 (((∑' j, weight S j) * ∑' l, amount l) / 2)) := by
  apply ((total_limit S).div_const 2).congr'
  filter_upwards with m
  rw [prob,Set.inter_eq_self_of_subset_left (trial_sub S m)]
  rw [u,show (4:ℝ) = 2^2 by norm_num,pow_right_comm]
  field_simp

end Typical
