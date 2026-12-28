module
public import Carries.Definitions
public import Carries.Ordinary

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

lemma prefix_bound (s : Finset ℕ) (X : ℕ) :
    freq X (fun m => m+1 ∈ s) ≤ s.card / (X:ℝ) := by
  let t := (range X).filter fun m => m+1 ∈ s
  have ht : t.card ≤ s.card := by
    rw [← card_image_of_injective t Nat.succ_injective]
    apply card_le_card
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hm).2
  unfold freq mean
  apply div_le_div_of_nonneg_right _ (by positivity)
  classical
  change ∑ m ∈ range X, @ite ℝ (m+1 ∈ s) (Classical.propDecidable _) 1 0 ≤ (s.card:ℝ)
  simp_rw [show ∀ m : ℕ, @ite ℝ (m+1 ∈ s) (Classical.propDecidable _) 1 0 = (if m+1 ∈ s then 1 else 0) from fun m => by split_ifs <;> rfl]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ht

namespace Family
variable {Z : Cut → Phase} {E : Set ℕ} (a : Family Z E)

lemma sparse_prefix (X i k : ℕ) :
    freq X (fun m => m+1 ∈ a.S (k+i)) ≤
      (a.S i).card / (X:ℝ) + ∑ j ∈ range k, q (j+i+1) := by
  induction k with
  | zero => simpa using prefix_bound (a.S i) X
  | succ k ih =>
    rw [Nat.succ_add,sum_range_succ,← add_assoc,a.step]
    refine le_trans (b := mean X (fun m => (@ite ℝ (m+1 ∈ a.S (k+i)) (Classical.propDecidable _) 1 0) +
      test (a.P (k+i)) m)) ?_ ?_
    · apply mean_mono
      intro m _
      dsimp only [test]
      have hh (ht : m+1 ∈ a.T (k+i)) := ((a.layer (k+i)).support _ ht).1
      simp only [mem_union]
      split_ifs <;> first | norm_num1; done | grind
    rw [mean_add]
    exact add_le_add ih ((test_le (a.layer _).pos X).trans (period_small (a.layer _).scale))

lemma sparse_bound (X i) :
    freq X (fun m => m+1 ∈ a.A) ≤ (a.S i).card / (X:ℝ) + ∑' j, q (j+i+1) := by
  obtain ⟨k,hk⟩ := (a.strict.tendsto_atTop.eventually (eventually_gt_atTop X)).exists
  have hp := hk.trans_le (a.strict.monotone (Nat.le_add_right k i))
  refine le_trans (b := freq X (fun m => m+1 ∈ a.S (k+i))) ?_
    ((a.sparse_prefix X i k).trans (add_le_add le_rfl ?_))
  · apply mean_mono
    intro m hm
    have hh : m+1 ∈ a.A → m+1 ∈ a.S (k+i) := a.tower.lock _ (by omega)
    split_ifs <;> grind
  exact ((summable_nat_add_iff i).mpr q_tail.summable).sum_le_tsum _ (fun _ _ => (q_pos _).le)

theorem density : thin a.A := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := ((tendsto_sum_nat_add (fun j => q (j+1))).eventually
    (gt_mem_nhds (half_pos hε))).exists
  have hl : Tendsto (fun X : ℕ => ((a.S i).card : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with X hx
  have hn : 0 ≤ freq X (fun m => m+1 ∈ a.A) := mean_nonneg (fun _ => by split <;> norm_num) _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact (a.sparse_bound X i).trans_lt ((add_lt_add hx hi).trans_eq (add_halves _))

end Family

end Carries
