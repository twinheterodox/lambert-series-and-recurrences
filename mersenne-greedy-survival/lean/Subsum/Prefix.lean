module
public import Subsum.Bits

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {A : Finset ℕ} {x : ℝ} {m X n r : ℕ}

def trace (m : ℕ) (x : ℝ) := (Icc 1 m).filter (fun i => w i ≤ rem x (i-1))

theorem trace_step (m : ℕ) (x : ℝ) :
    trace (m+1) x = if w (m+1) ≤ rem x m then insert (m+1) (trace m x) else trace m x := by
  unfold trace
  rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by ext; simp; omega,filter_insert]
  simp

theorem trace_mem (m : ℕ) (x : ℝ) : trace m x ∈ words m :=
  words_mem.mpr (filter_subset ..)

theorem trace_total (m : ℕ) (x : ℝ) : amount (trace m x) + rem x m = x := by
  induction m with
  | zero => simp [trace,rem,amount]
  | succ m ih =>
    rw [trace_step,rem]
    split
    · have ht : m+1 ∉ trace m x := fun hg => by
        have := (mem_Icc.mp (words_mem.mp (trace_mem m x) hg)).2
        omega
      rw [amount,sum_insert ht]
      unfold amount at ih
      linarith
    · exact ih

theorem rem_nn (hx : 0 ≤ x) (m : ℕ) : 0 ≤ rem x m := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [rem]; split <;> linarith

theorem trace_prefix (hr : r ≤ m) (x : ℝ) :
    trace r x = trace m x ∩ Icc 1 r := by
  ext i
  simp only [trace,mem_inter,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨⟨⟨h.1.1,h.1.2.trans hr⟩,h.2⟩,h.1⟩
  · exact fun h => ⟨h.2,h.1.2⟩

theorem prefix_pass (ha : A ∈ words m) (hx : 0 ≤ x) (ht : x ≤ T m) :
    Pass (amount A+x) m ∧ trace m (amount A+x) = A ∧ rem (amount A+x) m = x := by
  induction m generalizing A x with
  | zero =>
    have he : A = ∅ := eq_empty_of_forall_notMem fun t h => by
      have := mem_Icc.mp (words_mem.mp ha h)
      omega
    subst A
    simpa [Pass,amount,trace,rem] using And.intro hx ht
  | succ m ih =>
    have hp := (up (m+1)).trans (approx (by omega)).1
    by_cases hi : m+1 ∈ A
    · let B := A.erase (m+1)
      have hb : B ∈ words m := by
        refine words_mem.mpr fun t h => ?_
        have h' := mem_erase.mp h
        have := mem_Icc.mp (words_mem.mp ha h'.2)
        exact mem_Icc.mpr (by omega)
      have he : amount A+x = amount B+(w (m+1)+x) := by
        have hg := add_sum_erase A w hi
        unfold amount B
        linarith
      rw [he]
      obtain ⟨⟨hn,hs⟩,hh,hk⟩ := ih hb (add_nonneg hp.le hx) (by rw [tail_step]; linarith)
      have hg : w (m+1) ≤ w (m+1)+x := by linarith
      have hr : rem (amount B+(w (m+1)+x)) (m+1) = x := by
        rw [rem,hk,ite_eq_left hg]; ring
      refine ⟨⟨hn,fun i h => ?_⟩,?_,hr⟩
      · rcases Nat.eq_or_lt_of_le h with rfl|h
        · rwa [hr]
        · exact hs i (by omega)
      · rw [trace_step,hk,ite_eq_left hg,hh,insert_erase hi]
    · have hb : A ∈ words m := by
        refine words_mem.mpr fun t h => ?_
        have := mem_Icc.mp (words_mem.mp ha h)
        have : t ≠ m+1 := by rintro rfl; contradiction
        exact mem_Icc.mpr (by omega)
      obtain ⟨⟨hn,hs⟩,hh,hk⟩ := ih hb hx (by rw [tail_step]; linarith)
      have hg := (ht.trans_lt (tail_lt m)).not_ge
      have hr : rem (amount A+x) (m+1) = x := by rw [rem,hk,ite_eq_right hg]
      refine ⟨⟨hn,fun i h => ?_⟩,?_,hr⟩
      · rcases Nat.eq_or_lt_of_le h with rfl|h
        · rwa [hr]
        · exact hs i (by omega)
      · rw [trace_step,hk,ite_eq_right hg,hh]

end Subsum
