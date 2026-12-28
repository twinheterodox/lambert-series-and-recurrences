module
public import Carries.PrimeMean
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace Carries.Pool
open Filter Topology Finset
open scoped Classical

def Above (Y : ℕ) (g : Finset ℕ) := ∀ p ∈ g, Y < p

theorem pick {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (Y : ℕ) :
    ∃ g, primeSet g ∧ Above Y g ∧ r ≤ mass g ∧ mass g ≤ r + δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (Y:ℝ) (1/δ))
  have hn : Y < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hN)
  have hv : 1/δ < N := lt_of_le_of_lt (le_max_right _ _) hN
  let f := {p | Nat.Prime p}.indicator (fun n => (1:ℝ)/n)
  have hd : ¬ Summable (fun i => f (i+N)) :=
    mt (summable_nat_add_iff N).mp not_summable_one_div_on_primes
  have hex : ∃ n, r ≤ ∑ i ∈ range n, f (i+N) := by
    by_contra! h
    exact hd (summable_of_sum_range_le (fun i =>
      by unfold f Set.indicator; split <;> positivity) fun n => (h n).le)
  obtain ⟨k,hk⟩ : ∃ k, Nat.find hex = k+1 := by
    have hh := Nat.find_spec hex
    cases hn' : Nat.find hex with
    | zero => rw [hn',sum_range_zero] at hh; exact (hr.not_ge hh).elim
    | succ k => exact ⟨k,rfl⟩
  let t := (range (k+1)).filter (fun i => Nat.Prime (i+N))
  let g := t.image (· + N)
  have he : mass g = ∑ i ∈ range (k+1), f (i+N) := by
    rw [mass, show g = t.image (· + N) by rfl, sum_image
      (fun i _ j _ h => Nat.add_right_cancel h)]
    simp [t,sum_filter,f,Set.indicator]
  refine ⟨g,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    omega
  rw [he]
  refine ⟨hk ▸ Nat.find_spec hex, ?_⟩
  have h1 : ∑ i ∈ range k, f (i+N) < r :=
    lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
  rw [sum_range_succ]
  apply add_le_add h1.le
  simp only [f,Set.indicator,Set.mem_ofPred_eq]
  split
  · rw [div_le_iff₀ (by exact_mod_cast (show 0 < k+N by omega))]
    have he' := (div_lt_iff₀ hδ).mp hv
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) hδ.le]
  exact hδ.le

theorem fresh {r : ℝ} (h : 0 < r) (Y : ℕ) :
    ∃ g, primeSet g ∧ Above Y g ∧ r ≤ mass g ∧ mass g ≤ r+1 :=
  pick h zero_lt_one Y

end Carries.Pool
