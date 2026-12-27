module
public import Subsum.Pull

@[expose] public section

noncomputable section
namespace Subsum
open Finset
open scoped Classical

def branch (N Z : ℕ) (a : ℝ) (p e : ℕ) (K : MatrixN) : MatrixN :=
  fun v t => pull N p 1 e diag v t +
    blend (Ioc Z N) (W a) (fun d => pull N p d e K) v t

def forest (N Y Z : ℕ) (a r : ℝ) : ℕ → MatrixN
  | 0 => fun _ _ => 0
  | k+1 => blend (smoothSet Y N) (W a) fun p =>
    blend (Icc 1 N) (W 2) fun q =>
    blend (range (N+1)) (r ^ ·) fun e =>
    branch N Z a (p*q) e (forest N Y Z a r k)

variable {N Y Z m v i p q d e r s t : ℕ} {a x : ℝ} {K : MatrixN} {l b : List ℕ}

theorem blend_nn {S : Finset ℕ} {w : ℕ → ℝ} {K : ℕ → MatrixN}
    (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, ∀ v t, 0 ≤ K i v t)
    (v t : ℕ) : 0 ≤ blend S w K v t :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (hk i v t)

theorem branch_nn (hk : ∀ v t, 0 ≤ K v t) (N Z : ℕ) (a : ℝ) (p e v t : ℕ) :
    0 ≤ branch N Z a p e K v t :=
  add_nonneg (pull_nn ctrl_diag.nn ..)
    (blend_nn (W_nn a) (fun d => pull_nn hk N p d e) v t)

theorem forest_nn (hx : 0 ≤ x) (N Y Z : ℕ) (a : ℝ) (k v t : ℕ) :
    0 ≤ forest N Y Z a x k v t := by
  induction k generalizing v t with
  | zero => exact le_rfl
  | succ k ih =>
    rw [forest]
    exact blend_nn (W_nn a) (fun p => blend_nn (W_nn 2) (fun q =>
      blend_nn (fun n => pow_nonneg hx n) (fun e => branch_nn ih N Z a (p*q) e))) v t

theorem forest_min (hx : 0 ≤ x) (a : ℝ) (hp : p ∈ smoothSet Y N)
    (hq : q ∈ Icc 1 N) (he : e ≤ N) (Z k v t : ℕ) :
    W a p * (W 2 q * (x^e * branch N Z a (p*q) e (forest N Y Z a x k) v t)) ≤
      forest N Y Z a x (k+1) v t := by
  have hb (p q e : ℕ) := branch_nn (forest_nn hx N Y Z a k) N Z a (p*q) e
  have hw (n : ℕ) := pow_nonneg hx n
  rw [forest]
  refine le_trans ?_ (lower_blend (fun i _ => W_nn a i)
    (fun u _ => blend_nn (W_nn 2) (fun w => blend_nn hw (hb u w))) hp v t)
  apply mul_le_mul_of_nonneg_left _ (W_nn ..)
  refine le_trans ?_ (lower_blend (fun i _ => W_nn 2 i)
    (fun w _ => blend_nn hw (hb p w)) hq v t)
  exact mul_le_mul_of_nonneg_left
    (lower_blend (fun i _ => hw i) (fun u _ => hb p q u)
      (mem_range.mpr (Nat.lt_succ_of_le he)) v t) (W_nn ..)

theorem Segment.parts (h : Segment m Y Z v s t p q d i e r l b) (hs : 2*s ≤ m)
    (hn : v ≤ N) (hl : l.prod ≤ v) (ht : t ≤ v) (hz' : 1 ≤ Z) :
    p ∈ smoothSet Y N ∧ q ∈ Icc 1 N ∧ d ≤ N ∧ i ∈ Icc 1 N := by
  have hp := h.smooth.pos
  have hq := h.pos
  have hd := h.dpos
  have hi := h.high
  have he : p*q*d ≤ N := (Nat.le_mul_of_pos_right _ h.rest.prod_pos).trans
    (by rw [← h.prod]; exact hl.trans hn)
  have hpq := (Nat.le_mul_of_pos_right _ hd).trans he
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_mul_of_pos_right _ hq).trans hpq⟩,
    h.smooth⟩,mem_Icc.mpr ⟨hq,(Nat.le_mul_of_pos_left _ hp).trans hpq⟩,
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hq)).trans he,
    mem_Icc.mpr ⟨by omega,?_⟩⟩
  have hb := h.bound hs
  by_cases hx : 2 ≤ p*q*d
  · have hh := Nat.mul_le_mul_right i hx
    omega
  · have hw : p*q*d = 1 := by have := Nat.mul_pos (Nat.mul_pos hp hq) hd; omega
    have hu := Nat.le_mul_of_pos_left d (Nat.mul_pos hp hq)
    rcases h.kind with ⟨_,_,rfl⟩|⟨_,_⟩ <;> omega

end Subsum
