module
public import Subsum.Basic

@[expose] public section

noncomputable section
namespace Subsum
open Finset

def amount (A : Finset ℕ) := ∑ d ∈ A, w d

structure Near (x : ℝ) (m n : ℕ) (A : Finset ℕ) : Prop where
  last : n ∈ A
  limits : ∀ d ∈ A, m < d ∧ d ≤ n
  above : x ≤ amount A
  close : amount A - x < w n - u n

variable {x : ℝ} {m n : ℕ}

theorem selected (h : x ≤ u m) (n : ℕ) :
    rem x n ≤ x ∧ ∃ A : Finset ℕ,
      (∀ d ∈ A, m < d ∧ d ≤ n) ∧ amount A + rem x n = x := by
  induction n with
  | zero => exact ⟨le_rfl,∅,by simp,by simp [amount,rem]⟩
  | succ n ih =>
    obtain ⟨hl,A,ha,he⟩ := ih
    rw [rem]
    split
    · rename_i ht
      have hm : m < n+1 := lt_of_not_ge fun hb => (approx (Nat.succ_pos n)).1.not_ge
        (ht.trans (hl.trans (h.trans (anti hb))))
      have hn : n+1 ∉ A := fun hg => (Nat.lt_succ_self n).not_ge (ha _ hg).2
      refine ⟨by linarith [(approx (Nat.succ_pos n)).1,up (n+1)],insert (n+1) A,fun d hd => ?_,?_⟩
      · rcases mem_insert.mp hd with rfl|hd
        · exact ⟨hm,le_rfl⟩
        · exact ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩
      · unfold amount at he ⊢
        rw [sum_insert hn]
        linarith
    · exact ⟨hl,A,fun d hd => ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩,he⟩

theorem tight (h : x ≤ u m) (hn : ∀ j ≤ n, ∀ A, ¬ Near x m j A) : rem x n ≤ u n := by
  induction n with
  | zero => exact h.trans (anti (Nat.zero_le _))
  | succ n ih =>
    have hb := ih fun j hj => hn j (hj.trans (Nat.le_succ _))
    rw [rem]
    split
    · linarith [ustep n, (approx (Nat.succ_pos n)).1]
    rename_i ht
    apply le_of_not_gt
    intro bad
    obtain ⟨hl,A,ha,he⟩ := selected h n
    have hm : m < n+1 := lt_of_not_ge fun hg => bad.not_ge (hl.trans (h.trans (anti hg)))
    have hf : n+1 ∉ A := fun hg => (Nat.lt_succ_self n).not_ge (ha _ hg).2
    apply hn (n+1) le_rfl (insert (n+1) A)
    refine ⟨mem_insert_self ..,fun d hd => ?_,?_,?_⟩
    · rcases mem_insert.mp hd with rfl|hd
      · exact ⟨hm,le_rfl⟩
      · exact ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩
    all_goals
      unfold amount at he ⊢
      rw [sum_insert hf]
      linarith

theorem survive (hx : 0 ≤ x) (h : x ≤ u m) (hn : ∀ j ≤ n, ∀ A, ¬ Near x m j A) :
    Pass x n :=
  ⟨hx,fun i hi => (tight h (fun j hj => hn j (hj.trans hi))).trans (tail_ge i)⟩

end Subsum
