module
public import Carries.Definitions
public import Carries.Agreement

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
open Pool
variable {r : ℝ} {T D : ℕ}

theorem harmonic : ¬ Summable δ := by
  have h := mt (summable_nat_add_iff (f := fun n => (1:ℝ)/(n:ℕ)) 1).mp
    Real.not_summable_one_div_natCast
  unfold δ
  simpa only [Nat.cast_add,Nat.cast_one] using h

namespace Series
variable (a : Series r T D)

lemma contains (i) : a.G i ⊆ a.S (i+1) := by
  rw [(a.data i).join]
  exact subset_union_right

lemma sep_aux {i j : ℕ} (h : i < j) : Disjoint (a.G i) (a.G j) := by
  apply Disjoint.mono_left ((a.contains i).trans (a.tower.grow h))
  exact separate (a.data j).large (fun _ hp => ((a.data j).newPrime _ hp).le)

lemma sep {i j : ℕ} (h : i ≠ j) : Disjoint (a.G i) (a.G j) := by
  rcases lt_or_gt_of_ne h with h'|h'
  · exact a.sep_aux h'
  exact (a.sep_aux h').symm

theorem rich : Rich (unionOf a.S) := by
  let f := ({p | p ∈ unionOf a.S ∧ Nat.Prime p} : Set ℕ).indicator (fun n => (1:ℝ)/n)
  intro hf
  change Summable f at hf
  have hn (n : ℕ) : 0 ≤ f n := by unfold f Set.indicator; split <;> positivity
  refine harmonic (summable_of_sum_range_le (fun i => (δ_pos i).le)
    (c := ∑' n, f n) (fun X => ?_))
  have he (i) : mass (a.G i) = ∑ p ∈ a.G i, f p := by
    refine sum_congr rfl fun p hp => ?_
    exact (Set.indicator_of_mem (show p ∈ {p | p ∈ unionOf a.S ∧ Nat.Prime p} from
      ⟨in_union _ (i+1) (a.contains i hp),(a.data i).primes _ hp⟩) (fun n => (1:ℝ)/n)).symm
  apply (sum_le_sum (s := range X) (fun i _ => (a.data i).low)).trans
  simp only [he]
  rw [← sum_biUnion (fun i _ j _ h => a.sep h)]
  exact hf.sum_le_tsum _ (fun _ _ => hn _)

end Series

end Carries
