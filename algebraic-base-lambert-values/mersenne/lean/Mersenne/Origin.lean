module

public import Mixed.CyclotomicLocal
public import Mersenne.Loss
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3.Mix Finset Polynomial

set_option linter.concreteInstances false

variable {K a : ℕ}

local notation "t" => (RatFunc.X : RatFunc ℂ)
local notation "R₀" => (regularAt (0:ℂ))

theorem minima (K a : ℕ) (ha : a ≤ K) :
    2*(∑ c ∈ Icc 1 K, min a c)+a*(a-1) = 2*(a*K) := by
  induction K,ha using Nat.le_induction with
  | base =>
    rw [sum_congr rfl (fun c hc ↦ min_eq_right (mem_Icc.mp hc).2),mul_comm 2,
        QZeta3.sum_Icc_id_mul_two]
    cases a with
    | zero => simp
    | succ a => rw [Nat.add_sub_cancel];ring
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k+1),min_eq_left (by omega : a ≤ k+1)]
    nlinarith

variable [Weights]

theorem gap_inv {a c : ℕ} (ha : c < a) :
    t^c / (t^a-t^c) ∈ R₀ := by
  have he : t^a-t^c = t^c*(t^(a-c)-1) := by
    rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le ha.le]
  rw [he,div_mul_eq_div_div,div_self (pow_ne_zero _ RatFunc.X_ne_zero),one_div]
  exact inv_geometric_mem_regularAt 0 _ (by rw [zero_pow (by omega)];norm_num)

theorem gap {a c : ℕ} (ha : a ≠ c) :
    t^(min a c) / (t^a-t^c) ∈ R₀ := by
  rcases ha.lt_or_gt with h|h
  · have ht : t^a/(t^a-t^c) = -(t^a/(t^c-t^a)) := by
      have e : t^a-t^c = -(t^c-t^a) := by ring
      exact (congrArg (fun u ↦ t^a/u) e).trans (div_neg_eq_neg_div _ _)
    rw [min_eq_left h.le,ht]
    exact (R₀).neg_mem (gap_inv h)
  rw [min_eq_right h.le]
  exact gap_inv h

theorem scaled_residue (ha : a ∈ Icc 1 K) (i j : ℕ) :
    t^(row K i + row K j) * (res t K (i+j) a / t^a) ∈ R₀ := by
  let s := (Icc 1 K).erase a
  let m := ∑ c ∈ s, min a c
  have h₁ : t^m / (derivative (F t K)).eval (t^a) ∈ R₀ := by
    rw [derivative_F_eval_eq_prod t K a ha]
    unfold m s
    rw [← prod_pow_eq_pow_sum,← prod_div_distrib]
    exact (R₀).prod_mem fun c hc ↦ gap (mem_erase.mp hc).1.symm
  have hl : m + a ≤ row K i + row K j + a*(i+j) := by
    have he := minima K a (mem_Icc.mp ha).2
    rw [← add_sum_erase (Icc 1 K) (fun c ↦ min a c) ha,min_self] at he
    have hd := doubled K i j a
    unfold m s;omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl
  have ht := (R₀).mul_mem ((R₀).pow_mem (base_mem_regularAt 0) d) h₁
  rw [res,div_right_comm,← mul_div_assoc,← mul_div_assoc,← pow_add,hd,pow_add,pow_add,
    mul_right_comm (t^m) (t^a),mul_div_cancel_right₀ _ (pow_ne_zero a RatFunc.X_ne_zero),
    mul_comm (t^m),mul_div_assoc]
  exact ht

end Mersenne
