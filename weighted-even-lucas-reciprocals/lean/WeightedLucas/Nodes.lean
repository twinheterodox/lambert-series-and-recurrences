module

public import WeightedLucas.Weighted
public import LambertAlgebraic.Nodes
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
namespace WeightedLucas
open QCatalan.Generic Polynomial Finset
variable {z : ℂ} {K a : ℕ}

open LambertAlgebraic (norm_base)

theorem distinct_nodes (hz : 1 < ‖z‖) : Function.Injective (fun i : ℕ ↦ z^(2*i)) := by
  intro i j he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (LambertAlgebraic.distinct_nodes hz he)

def piece (z : ℂ) (K a : ℕ) :=
  ∏ j ∈ (Icc 1 K).erase a, (X-C (z^(2*j)))

theorem split_F (z : ℂ) (ha : a ∈ Icc 1 K) :
    F z K = (X-C (z^(2*a)))*piece z K a := (mul_prod_erase _ _ ha).symm

theorem split_D (z : ℂ) (ha : a ∈ Icc 1 K) :
    D z K = factor z a * omitFactor z K a := (mul_prod_erase _ _ ha).symm

theorem factor_eq (hz : 1 < ‖z‖) (a : ℕ) :
    X-C (z^(2*a)) = C (-(z^(2*a)))*factor z a := by
  rw [factor,mul_sub,mul_one,← mul_assoc,← map_mul,neg_mul,inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (norm_base hz)),map_neg,map_neg,map_one]
  ring

theorem F_eq (hz : 1 < ‖z‖) (K : ℕ) : F z K = C (nrm z K)*D z K := by
  simp only [F,factor_eq hz,prod_mul_distrib,← map_prod,D,nrm]
  rw [prod_neg,prod_pow_eq_pow_sum,← Finset.mul_sum,QZeta3.sum_Icc_id_eq_AK]
  have h : 2 * QZeta3.AK K = K * (K + 1) := by
    unfold QZeta3.AK
    apply Nat.mul_div_cancel'
    rcases Nat.even_or_odd K with h|h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr h)).two_dvd _
  simp [h]

theorem piece_eq (hz : 1 < ‖z‖) (ha : a ∈ Icc 1 K) :
    piece z K a = C (nrm z K / -(z^(2*a)))*omitFactor z K a := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (z^(2*a)))
  rw [← split_F z ha,F_eq hz,split_D z ha,factor_eq hz a]
  rw [mul_mul_mul_comm,← map_mul,mul_div_cancel₀ _ (neg_ne_zero.mpr
    (pow_ne_zero _ (norm_base hz)))]

theorem poly_split (hz : 1 < ‖z‖) (K : ℕ) (P : ℂ[X]) :
    P = (∑ a ∈ Icc 1 K,
      C (P.eval (z^(2*a)) / (derivative (F z K)).eval (z^(2*a))) * piece z K a) +
        F z K * (P /ₘ F z K) := by
  let v := fun j : ℕ ↦ z^(2*j)
  let s := Icc 1 K
  have hd : (P %ₘ F z K).degree < (s.card : WithBot ℕ) := by
    have h := degree_modByMonic_lt P (F_monic z K)
    rw [degree_eq_natDegree (F_monic z K).ne_zero,F_natDegree] at h
    simpa [s,Nat.card_Icc] using h
  have he : P %ₘ F z K = Lagrange.interpolate s v (fun a ↦ P.eval (z^(2*a))) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (distinct_nodes hz).injOn hd ?_
    intro a ha
    have ht := congrArg (fun Q : ℂ[X] ↦ Q.eval (z^(2*a))) (modByMonic_add_div P (F z K))
    have h0 : (F z K).eval (z^(2*a)) = 0 := by rw [split_F z ha];simp
    simpa [v,h0] using ht
  refine (modByMonic_add_div P (F z K)).symm.trans ?_
  rw [he,Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
  congr 1
  refine sum_congr rfl fun a ha ↦ ?_
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal ha,← Lagrange.nodal_erase_eq_nodal_div ha]
  change C (((derivative (F z K)).eval (z^(2*a)))⁻¹)*piece z K a*C (P.eval (z^(2*a))) = _
  rw [div_eq_mul_inv,map_mul]
  ring

end WeightedLucas
