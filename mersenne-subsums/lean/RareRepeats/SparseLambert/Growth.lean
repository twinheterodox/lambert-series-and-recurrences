module

public import RareRepeats.SparseLambert.Conditions
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem count (d : ℕ) (hd : 0 < d) : 2^d.primeFactors.card ≤ d := by
  calc
    _ = ∏ _p ∈ d.primeFactors, 2 := (prod_const ..).symm
    _ ≤ ∏ p ∈ d.primeFactors, p :=
      prod_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ _ := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)

theorem weighted (d : ℕ) (hd : 0 < d) :
    256^d.primeFactors.card ≤ d*256^256 := by
  have hc : (d.primeFactors.filter (· < 256)).card ≤ 256 := by
    apply le_trans _ (card_range 256).le
    apply card_le_card
    exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  calc
    _ = ∏ _p ∈ d.primeFactors, 256 := (prod_const ..).symm
    _ ≤ ∏ p ∈ d.primeFactors, p * (if p < 256 then 256 else 1) := by
      apply prod_le_prod
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      split <;> omega
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_ite, prod_const, prod_const, one_pow, mul_one]
      exact Nat.mul_le_mul (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
        (Nat.pow_le_pow_right (by decide) hc)

theorem choices_exist (d : ℕ) (hd : 16 * 256^256 < d) :
    2^d.primeFactors.card * (d.sqrt+d.sqrt) * 2^d.primeFactors.card < d := by
  have hp : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = 16 * (256^d.primeFactors.card) * (d.sqrt*d.sqrt)^2 := by
      rw [show 256 = 2^8 by decide, ← pow_mul, mul_comm 8, pow_mul];ring
    _ ≤ 16 * (d*256^256) * d^2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (weighted d hp))
        (Nat.pow_le_pow_left (Nat.sqrt_le d) _)
    _ = 16 * 256^256 * d^3 := by ring
    _ < d * d^3 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = _ := by ring

theorem exp_lower (l : ℕ) (hl : 20 ≤ l) : 100*(l+1)^2 ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2 l]
    nlinarith

theorem scale (d u : ℕ) (hd : 0 < d) (h₀ : 2^20 ≤ d.sqrt) (hu : d.sqrt < u) :
    3 * (Nat.log 2 d + 1) < u ∧
    (2*d+u)^(d.primeFactors.card+1) * d^3 * 2^(3*(Nat.log 2 d + 1)) ≤ 2^u := by
  let l := Nat.log 2 u
  have hu' : 0 < u := by omega
  have hl : 20 ≤ l := Nat.le_log_of_pow_le (by decide) (h₀.trans hu.le)
  have hl' : 100*(l+1)^2 ≤ u := (exp_lower l hl).trans (Nat.pow_log_le_self 2 hu'.ne')
  have h₁ : u ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) u).le
  have h₂ : d < 2^(2*(l+1)) := by
    rw [mul_comm,pow_mul]
    exact (Nat.lt_succ_sqrt' d).trans_le (Nat.pow_le_pow_left (hu.trans_le h₁) _)
  have h₃ : 2*d+u ≤ 2^(2*(l+1)+2) := by
    have : u ≤ 2^(2*(l+1)) := h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add]
    omega
  have h₄ := Nat.log_lt_of_lt_pow hd.ne' h₂
  have h₅ := Nat.le_log_of_pow_le (by decide : 1<2) (count d hd)
  refine ⟨by nlinarith,?_⟩
  calc
    _ ≤ (2^(2*(l+1)+2))^(2*(l+1)+1) * (2^(2*(l+1)))^3 * 2^(3*(Nat.log 2 d + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        ((Nat.pow_le_pow_left h₃ _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
        (Nat.pow_le_pow_left h₂.le 3))
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

end SparseLambert
