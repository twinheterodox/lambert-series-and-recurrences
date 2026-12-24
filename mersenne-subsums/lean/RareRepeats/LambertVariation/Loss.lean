module

public import RareRepeats.LambertVariation.Shift

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

theorem inv_pairs (H : ℕ) : ∑ j ∈ Icc 1 H, (1:ℝ)/((j:ℝ)*(j+1)) ≤ 1 := by
  have eq : ∑ j ∈ Icc 1 H, (1:ℝ)/((j:ℝ)*(j+1)) = 1-1/((H:ℝ)+1) := by
    induction H with
    | zero => simp
    | succ H ih =>
      rw [show Icc 1 (H+1) = insert (H+1) (Icc 1 H) by ext; simp;omega,
        sum_insert (by simp),ih]
      push_cast
      field_simp
      ring
  rw [eq]
  exact sub_le_self _ (by positivity)

namespace Sample
variable {D : Sample} {P Q : ℕ → Prop} {r s : ℝ}

/-- The cost is relative to the density predicted by the local constraints. -/
def Loss (D : Sample) (P : ℕ → Prop) (r : ℝ) :=
  ∑ n ∈ D.pool, mark (P n) ≤ D.base*r

theorem Loss.weaken (h : D.Loss P r) (hs : r ≤ s) : D.Loss P s :=
  le_trans h (mul_le_mul_of_nonneg_left hs D.base_nn)

theorem Loss.mono (h : D.Loss P r) (hs : ∀ n ∈ D.pool, Q n → P n) : D.Loss Q r :=
  le_trans (sum_le_sum fun n hn => mark_le (hs n hn)) h

theorem Loss.union (h : D.Loss P r) (k : D.Loss Q s) :
    D.Loss (fun n => P n ∨ Q n) (r+s) := by
  unfold Loss
  rw [mul_add]
  refine le_trans ?_ (add_le_add h k)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have hp := mark_nn (P n)
  have hq := mark_nn (Q n)
  by_cases e : P n ∨ Q n
  · rw [mark_yes e]
    rcases e with e|e
    · rw [mark_yes e];linarith
    · rw [mark_yes e];linarith
  · rw [mark_no e];linarith

theorem loss_any {ι : Type} {S : Finset ι} {B : ι → ℕ → Prop} {f : ι → ℝ}
    (h : ∀ i ∈ S, D.Loss (B i) (f i)) :
    D.Loss (fun n => ∃ i ∈ S, B i n) (∑ i ∈ S, f i) := by
  unfold Loss
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_comm]
  apply sum_le_sum
  intro n _
  by_cases e : ∃ i ∈ S, B i n
  · obtain ⟨i,hi,hb⟩ := e
    exact (mark_le (fun _ => hb)).trans
      (single_le_sum (f:=fun j => mark (B j n)) (fun _ _ => mark_nn _) hi)
  · rw [mark_no e]
    exact sum_nonneg fun _ _ => mark_nn _

theorem loss_list {ι : Type} {S : Finset ι} {B : ι → ℕ → Prop}
    (h : ∀ i ∈ S, D.Loss (B i) r) :
    D.Loss (fun n => ∃ i ∈ S, B i n) (S.card*r) := by
  simpa only [sum_const,nsmul_eq_mul] using loss_any (f:=fun _ => r) h

theorem Loss.avoid (h : D.Loss P r) (hr : r < 1/2) : ∃ n ∈ D.pool, ¬P n := by
  by_contra! hn
  have he : ∑ n ∈ D.pool, mark (P n) = D.pool.card := by
    rw [sum_congr rfl (fun n hm => mark_yes (hn n hm)),sum_const,nsmul_eq_mul,mul_one]
  have hp := mul_lt_mul_of_pos_left hr ((exp_pos _).trans_le D.base_lb)
  unfold Loss at h
  linarith [D.size]

theorem loss_threshold {f : ℕ → ℝ} (hf : ∀ n ∈ D.pool, 0 ≤ f n)
    (hs : ∑ n ∈ D.pool, f n ≤ D.base * (r*s)) (h : 0 < s) :
    D.Loss (fun n => s < f n) r := by
  unfold Loss
  apply le_of_mul_le_mul_right _ h
  rw [sum_mul,mul_assoc]
  refine le_trans (sum_le_sum ?_) hs
  intro n hn
  by_cases he : s < f n
  · rw [mark_yes he,one_mul];exact he.le
  · rw [mark_no he,zero_mul];exact hf n hn

end Sample
end LambertVariation.Sieve
