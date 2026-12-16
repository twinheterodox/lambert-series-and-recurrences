module

public import PrimeWords.Subsequence
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type} [DecidableEq α]

theorem hits_le (x w : List α) : hits x w ≤ x.length^w.length := by
  induction x generalizing w with
  | nil => cases w <;> simp [hits]
  | cons a x ih =>
    cases w with
    | nil => simp [hits]
    | cons b w =>
      rw [hits,List.length_cons,List.length_cons]
      apply (Nat.add_le_add (ih (b::w)) (show
        (if a = b then hits x w else 0) ≤ x.length^w.length by split;exact ih _;omega)).trans
      rw [List.length_cons,pow_succ,← Nat.mul_succ, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem hits_cap {x w : List α} {d X : ℕ} (h : w.length ≤ d)
    (hl : x.length ≤ X) (hp : 0 < X) : hits x w ≤ X^d :=
  (hits_le x w).trans ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hp h))

theorem front_step {x w : List α} {d X : ℕ} (h : w.length ≤ d)
    (hl : x.length ≤ X) (hp : 0 < X) (a : α) :
    hits x w ≤ hits (a::x) w ∧ hits (a::x) w ≤ hits x w + X^(d-1) := by
  cases w with
  | nil => simp [hits]
  | cons b t =>
    have ht := hits_cap (x:=x) (w:=t) (d:=d-1) (by simp at h;omega) hl hp
    rw [hits]
    split <;> omega

theorem rear_step {x w : List α} {d X : ℕ} (h : w.length ≤ d)
    (hl : x.length ≤ X) (hp : 0 < X) (a : α) :
    hits x w ≤ hits (x++[a]) w ∧ hits (x++[a]) w ≤ hits x w + X^(d-1) := by
  induction w using List.reverseRecOn with
  | nil => simp [hits]
  | append_singleton t b _ =>
    have ht := hits_cap (x:=x) (w:=t) (d:=d-1) (by simp at h;omega) hl hp
    rw [hits_snoc]
    split <;> omega

theorem front_diff {u x w : List α} {d X : ℕ} (h : w.length ≤ d)
    (hl : u.length+x.length ≤ X) (hp : 0 < X) :
    hits x w ≤ hits (u++x) w ∧ hits (u++x) w ≤ hits x w + u.length * X^(d-1) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.length_cons] at hl
    have hh := ih (by omega)
    have hh' := front_step (x:=u++x) h (by rw [List.length_append];omega) hp a
    rw [List.cons_append,List.length_cons,Nat.succ_mul]
    omega

theorem rear_diff {u x w : List α} {d X : ℕ} (h : w.length ≤ d)
    (hl : x.length+u.length ≤ X) (hp : 0 < X) :
    hits x w ≤ hits (x++u) w ∧ hits (x++u) w ≤ hits x w + u.length * X^(d-1) := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u a ih =>
    simp only [List.length_append,List.length_singleton] at hl
    have hh := ih (by omega)
    have hh' := rear_step (x:=x++u) h (by rw [List.length_append];omega) hp a
    rw [← List.append_assoc,List.length_append,List.length_singleton,Nat.succ_mul]
    omega

theorem sandwich_diff {u x v w : List α} {d X : ℕ} (h : w.length ≤ d)
    (hl : u.length+x.length+v.length ≤ X) (hp : 0 < X) :
    |(hits (u++x++v) w:ℤ) - hits x w| ≤ (((u.length+v.length)*X^(d-1):ℕ):ℤ) := by
  have hf := front_diff (x:=x) (u:=u) h (by omega) hp
  have hr := rear_diff (x:=u++x) (u:=v) h (by simpa using hl) hp
  rw [Nat.add_mul,abs_of_nonneg (by omega)]
  omega

end PrimeWords
