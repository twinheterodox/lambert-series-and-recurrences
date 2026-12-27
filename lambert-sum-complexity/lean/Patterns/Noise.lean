module
public import Patterns.Pick

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

noncomputable section
namespace Patterns
open Finset E257 Real E257.Grid.Draw
variable {b Q C K N : ℕ} {f u : ℕ → ℤ}

theorem signed_read (hf : ∀ m, |f m| ≤ C) (n : ℕ) :
    |(contribution f n : ℝ)| ≤ (C:ℝ)*(F (Function.support f) n : ℝ) := by
  classical
  rw [contribution,F,Int.cast_sum,Int.cast_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases h : f i = 0
  · simp [wt, Function.mem_support,h]
  · simp [wt, Function.mem_support,h, ← Int.cast_abs]
    exact_mod_cast hf i

theorem signed_tail (hb : 2 ≤ b) (hf : ∀ m, |f m| ≤ C) (m : ℕ) :
    |tail b f m| ≤ (C:ℝ)*T (Function.support f) b m := by
  rw [tail,← Real.norm_eq_abs]
  have h' := ((tail_series (Function.support f) hb m).mul_left (C:ℝ))
  rw [← h'.tsum_eq]
  have bound (i : ℕ) : ‖(contribution f (m+i+1):ℝ) / (b:ℝ)^(i+1)‖ ≤
      (C:ℝ) * ((F (Function.support f) (m+i+1):ℝ)*(1/(b:ℝ))^(i+1)) := by
    rw [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast,one_div,inv_pow,
      ← mul_assoc,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact signed_read hf (m+i+1)
  have h := Summable.of_nonneg_of_le (fun i => norm_nonneg _) bound h'.summable
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum bound h'.summable)


theorem recovery (hu : Integral b f Q u) (n : ℕ) :
    (b:ℝ)*tail b f n = (contribution f (n+1):ℝ)+tail b f (n+1) := by
  have h := congrArg (Int.cast (R:=ℝ)) (hu.step n)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,hu.eqn,hu.eqn] at h
  apply mul_left_cancel₀ (by exact_mod_cast hu.pos.ne' : (Q:ℝ) ≠ 0)
  linarith only [h]

variable {ι : Type} [Fintype ι] {w : ι → ℤ}

def sumTail (b K : ℕ) (f : ℕ → ℤ) (w : ι → ℤ) (m : ι → ℕ) : ℝ :=
  ∑ x, (w x:ℝ) * tail b f (m x+K)

theorem one_bound (hw : ∀ x, |w x| = 1) (hf : ∀ m, |f m| ≤ C) (m : ι → ℕ)
    (K : ℕ) :
    |(∑ x, w x * contribution f (m x + K + 1):ℤ)|
      ≤ C * ∑ x, F (Function.support f) (m x + K + 1) := by
  apply (Int.cast_le (R:=ℝ)).mp
  rw [Int.cast_abs, Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [Int.cast_mul,abs_mul,← Int.cast_abs,hw,Int.cast_one,one_mul]
  exact signed_read hf _

theorem next_bound (hw : ∀ x, |w x| = 1) (hf : ∀ m, |f m| ≤ C)
    (hu : Integral b f Q u) (hb : 2 ≤ b) (m : ι → ℕ) (K : ℕ) :
    |(b:ℝ) * sumTail b K f w m - (↑(∑ x, w x * contribution f (m x + K + 1) : ℤ) : ℝ)| ≤
      C * ∑ x, T (Function.support f) b (m x + K + 1) := by
  rw [sumTail, mul_sum, Int.cast_sum, ← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [Int.cast_mul,mul_left_comm,recovery hu,mul_add,add_sub_cancel_left,abs_mul,
    ← Int.cast_abs,hw,Int.cast_one,one_mul]
  exact signed_tail hb hf _

theorem control (hw : ∀ x, |w x| = 1) (hf : ∀ m, |f m| ≤ C)
    (hu : Integral b f Q u) (hb : 2 ≤ b) (c : Fin N) (m : ι → Fin N → ℕ)
    {δ : ℝ} (he : (C:ℝ)*∑ x, loss (Function.support f) b K c (m x) < δ)
    (hl : δ ≤ |(↑(∑ x, w x * contribution f (m x c + K + 1) : ℤ):ℝ)|)
    {B : ℝ} (hcap : ∀ x, (F (Function.support f) (m x c + K + 1):ℝ) ≤ B) :
    let y i := sumTail b K f w (fun x => m x i)
    (∑ i ∈ univ.erase c, |y i|) < |y c| ∧
    (∑ i, |y i|) ≤ C*(Fintype.card ι:ℝ)*B + δ := by
  let y i := sumTail b K f w (fun x => m x i)
  let J i := (↑(∑ x, w x * contribution f (m x i + K + 1) : ℤ):ℝ)
  let Z i := ∑ x, (F (Function.support f) (m x i + K + 1):ℝ)
  have hJ i : |J i| ≤ C * Z i := by
    have h := Int.cast_le (R:=ℝ) |>.mpr (one_bound hw hf (fun x => m x i) K)
    rw [Int.cast_abs, Int.cast_mul,Int.cast_natCast,Int.cast_sum,Int.cast_sum] at h
    rw [← Int.cast_sum] at h
    exact h
  have ht i := next_bound hw hf hu hb (fun x => m x i) K
  have he' : (∑ i ∈ univ.erase c, |J i|) + (∑ i, |(b:ℝ)*y i - J i|) < δ := by
    unfold loss at he
    rw [sum_add_distrib,mul_add,sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x i =>
      T (Function.support f) b (m x i + K + 1)),mul_sum,mul_sum] at he
    exact lt_of_le_of_lt (add_le_add (sum_le_sum fun i _ => hJ i)
      (sum_le_sum fun i _ => ht i)) he
  rw [← sum_erase_add _ _ (mem_univ c)] at he'
  have ho : (b:ℝ)*(∑ i ∈ univ.erase c, |y i|) ≤
      (∑ i ∈ univ.erase c, |J i|) + ∑ i ∈ univ.erase c, |(b:ℝ)*y i - J i| := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simpa only [add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,
      abs_mul,Nat.abs_cast] using abs_add_le (J i) ((b:ℝ)*y i - J i)
  have hd : |J c| ≤ (b:ℝ)*|y c| + |(b:ℝ)*y c - J c| := by
    simpa [abs_mul,sub_sub_cancel,abs_sub_comm] using abs_sub ((b:ℝ)*y c) ((b:ℝ)*y c-J c)
  have hd' : (b:ℝ)*|y c| ≤ |J c| + |(b:ℝ)*y c - J c| := by
    simpa [abs_mul] using abs_add_le (J c) ((b:ℝ)*y c-J c)
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  change δ ≤ |J c| at hl
  change (∑ i ∈ univ.erase c, |y i|) < |y c| ∧ (∑ i, |y i|) ≤ _
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) b)
    linarith only [ho,hd,he',hl]
  · have hh : |J c| ≤ C*(Fintype.card ι:ℝ)*B := by
      apply (hJ c).trans
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simpa using (sum_le_sum (s:=univ) (fun x _ => hcap x))
    refine (le_mul_of_one_le_left (sum_nonneg fun i _ => abs_nonneg (y i)) hb').trans ?_
    rw [← sum_erase_add _ _ (mem_univ c),mul_add]
    linarith only [ho,hd',he',hh]

end Patterns
