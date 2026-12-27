module
public import Typical.Spacing
public import Typical.Generic

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Metric

structure Stage (D : Set ℝ) (d : ℝ) where
  f : ℝ → ℝ
  r : ℝ
  pos : 0 < r
  small : r ≤ 1
  control : ∀ x ∈ D, ∀ y ∈ D, (f x = f y ∧ |x-y| ≤ r^d) ∨
    ∀ a ∈ closedBall (f x) r, ∀ b ∈ closedBall (f y) r, |x-y| ≤ 16 * |a-b|^d

variable {D : Set ℝ} {d : ℝ}

def box (p : Stage D d) (x : ℝ) := closedBall (p.f x) p.r

def offset (p : Stage D d) (x : ℝ) :=
  (x - Function.invFunOn p.f D (p.f x)) * p.r / (4*p.r^d)

lemma offset_bound (p : Stage D d) (hd : 0 < d) (x : ℝ) (hx : x ∈ D) :
    |offset p x| ≤ p.r/4 := by
  have hr := p.pos
  let a := Function.invFunOn p.f D (p.f x)
  have ha : a ∈ D ∧ p.f a = p.f x := Function.invFunOn_pos ⟨x,hx,rfl⟩
  have hb : |x-a| ≤ p.r^d := by
    rcases p.control x hx a ha.1 with h|h
    · exact h.2
    have hc := h _ (mem_closedBall_self hr.le) _ (mem_closedBall_self hr.le)
    rw [ha.2,sub_self,abs_zero,Real.zero_rpow hd.ne',mul_zero] at hc
    exact hc.trans (by positivity)
  change |(x-a)*p.r/(4*p.r^d)| ≤ _
  rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos (by positivity : 0 < 4*p.r^d),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hb hr.le]

lemma offset_eq (p : Stage D d) {x y : ℝ} (he : p.f x = p.f y) :
    |x-y| * p.r = |offset p x - offset p y| * (4*p.r^d) := by
  have hr := p.pos
  unfold offset
  rw [he,← sub_div,← sub_mul,sub_sub_sub_cancel_right,abs_div,abs_mul,abs_of_pos hr,
    abs_of_pos (by positivity : 0 < 4*p.r^d),div_mul_cancel₀ _ (by positivity)]

def refines (S : Set ℝ) (p q : Stage D d) := q.r ≤ p.r/2 ∧
  ∀ x ∈ D, box q x ⊆ box p x ∩ Sᶜ

end Typical
