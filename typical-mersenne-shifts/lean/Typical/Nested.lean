module
public import Typical.Refine

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Metric

lemma nest_all {D : Set ℝ} {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    (p : Stage D d) {S : ℕ → Set ℝ} (hs : ∀ n, holes (S n)) :
    ∃ F : ℝ → ℝ, (∀ x ∈ D, F x ∈ box p x ∧ ∀ n, F x ∉ S n) ∧
      ∀ x ∈ D, ∀ y ∈ D, |x-y| ≤ 16 * |F x-F y|^d := by
  let P : ℕ → Stage D d := Nat.rec p (fun n q => (next_stage hd hu q (hs n)).choose)
  have hP (n : ℕ) : refines (S n) (P n) (P (n+1)) :=
    (next_stage hd hu (P n) (hs n)).choose_spec
  have hQ (n : ℕ) : (P n).r ≤ u n := by
    induction n with
    | zero => rw [u_zero]; exact p.small
    | succ n ih => linarith [(hP n).1,step n]
  have hb (x : ℝ) (hx : x ∈ D) : ∃ z, ∀ n, z ∈ box (P n) x := by
    obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => box (P n) x) (fun n => fun _ ht => ((hP n).2 x hx ht).1)
      (fun n => ⟨_, mem_closedBall_self (P n).pos.le⟩)
      (isCompact_closedBall _ _) (fun _ => isClosed_closedBall)
    exact ⟨a,Set.mem_iInter.mp ha⟩
  choose! F hF using hb
  refine ⟨F,fun x hx => ⟨hF x hx 0,fun n => ((hP n).2 x hx (hF x hx (n+1))).2⟩,?_⟩
  intro x hx y hy
  by_cases e : x = y
  · rw [e,sub_self,abs_zero]
    positivity
  have ht : Tendsto (fun n => u n ^ d) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.zero_rpow hd.ne'] using
      (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto.comp u_tends
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr e)))).exists
  rcases (P n).control x hx y hy with ⟨_,h⟩|h
  · exact False.elim ((h.trans (Real.rpow_le_rpow (P n).pos.le (hQ n) hd.le)).not_gt hn)
  · exact h _ (hF x hx n) _ (hF y hy n)

lemma coding {d : ℝ} (hd : 0 < d) (hu : d < 1/2) {I : Set ℝ} (ho : IsOpen I)
    (hi : I.Nonempty) {S : ℕ → Set ℝ} (hs : ∀ n, holes (S n)) :
    ∃ (D : Set ℝ) (F : ℝ → ℝ), (interior D).Nonempty ∧
      (∀ x ∈ D, F x ∈ I ∧ ∀ n, F x ∉ S n) ∧
      ∀ x ∈ D, ∀ y ∈ D, |x-y| ≤ 16 * |F x-F y|^d := by
  obtain ⟨t,ht⟩ := hi
  obtain ⟨R,hR,hI⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ht)
  let r := min R 1
  have hr : 0 < r := by unfold r; positivity
  let D := Set.Ioo (0:ℝ) (r^d)
  have hc : ∀ x ∈ D, ∀ y ∈ D, |x-y| ≤ r^d := by
    rintro x ⟨a,b⟩ y ⟨c,e⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  let p : Stage D d := ⟨fun _ => t,r,hr,min_le_right _ _,
    fun x hx y hy => Or.inl ⟨rfl,hc x hx y hy⟩⟩
  obtain ⟨F,hF,hb⟩ := nest_all hd hu p hs
  refine ⟨D,F,by unfold D; rw [isOpen_Ioo.interior_eq]; exact Set.nonempty_Ioo.mpr (by positivity),
    fun x hx => ⟨?_,(hF x hx).2⟩,hb⟩
  exact hI (closedBall_subset_closedBall (min_le_left R 1) (hF x hx).1)

end Typical
