module
public import Subsum.Prefix
public import Subsum.FiniteCover

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {A : Finset ℕ} {x : ℝ} {m X r : ℕ}

theorem prefix_extend (ha : A ∈ words m) (hx : 0 ≤ x) (hu : x ≤ u m)
    (hp : Pass x X) : Pass (amount A+x) X ∧ trace m (amount A+x) = A := by
  obtain ⟨⟨hn,ht⟩,he,hr⟩ := prefix_pass ha hx (hu.trans (tail_ge _))
  have hh := prefix_pass (A:=∅) (by simp [words_mem]) hx (hu.trans (tail_ge _))
  have h₀ : rem x m = x := by simpa [amount] using hh.2.2
  have same (i : ℕ) (hi : m ≤ i) : rem (amount A+x) i = rem x i := by
    induction i, hi using Nat.le_induction with
    | base => exact hr.trans h₀.symm
    | succ i _ ih => rw [rem,rem,ih]
  refine ⟨⟨hn,fun i hi => ?_⟩,he⟩
  rcases le_total i m with h|h
  · exact ht i h
  · rw [same i h]
    exact hp.2 _ hi

theorem prefix_inside (ha : A ∈ words m) (hx : amount A ≤ x) (hu : x ≤ amount A+u m) :
    trace m x = A ∧ (¬Pass x X → Miss m X (x-amount A)) := by
  have hh := prefix_pass ha (sub_nonneg.mpr hx) (show x-amount A ≤ T m by linarith [tail_ge m])
  rw [add_sub_cancel] at hh
  refine ⟨hh.2.1,fun hp => ⟨by linarith,by linarith,fun h => hp ?_⟩⟩
  simpa only [add_sub_cancel] using
    (prefix_extend ha (sub_nonneg.mpr hx) (by linarith) h).1

theorem prefix_outside (hi : m ≤ X) (hp : Pass x X) :
    amount (trace m x) ≤ x ∧ x ≤ amount (trace m x)+T m := by
  have ht := trace_total m x
  constructor <;> linarith [rem_nn hp.1 m,hp.2 m hi]

theorem amount_nn (ha : A ∈ words m) : 0 ≤ amount A :=
  sum_nonneg fun i hi => (up i).le.trans (approx (mem_Icc.mp (words_mem.mp ha hi)).1).1.le

theorem amount_le (ha : A ∈ words m) : amount A + T m ≤ E :=
  (prefix_pass ha ((up m).le.trans (tail_ge _)) le_rfl).1.2 0 (Nat.zero_le _)

theorem tail_bound (hm : 0 < m) : T m ≤ u m + 2*u (2*m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  linarith [tail_lt m,(approx (by omega : 0 < m+1)).2]

theorem early_prefix (hr : r ≤ m) (ha : A ∈ words r) (hx : amount A ≤ x)
    (hu : x ≤ amount A+u m) : trace r x = A :=
  (prefix_inside (X:=0) ha hx (hu.trans (add_le_add le_rfl (anti hr)))).1

end Subsum
