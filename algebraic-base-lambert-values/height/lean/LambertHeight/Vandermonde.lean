module

public import LambertAlgebraic.Circle
public import QZeta3.Leading

@[expose] public section
noncomputable section

/- The complex form of the determinant calculation in QZeta3.Leading.
Adapted from uplift-universal-inc/qzeta_3-irrationality, revision d12d56f. -/

namespace LambertHeight
open Polynomial Finset Matrix QZeta3.Generic
open QZeta3 (AK eK sum_Icc_eq_fin prod_Icc_eq_fin sum_Icc_id_eq_AK sum_card_Ioi_fin)
variable {z : ℂ}

def nodes (z : ℂ) (K : ℕ) (i : Fin K) : ℂ := z ^ (i.val + 1)

theorem F_eq_nodal (z : ℂ) (K : ℕ) :
    F z K = Lagrange.nodal univ (nodes z K) := by
  simpa [F, Lagrange.nodal, nodes] using prod_Icc_eq_fin K (fun a => X - C (z ^ a))

theorem prod_derivative_nodal (K : ℕ) (v : Fin K → ℂ) :
    (∏ i, (derivative (Lagrange.nodal univ v)).eval (v i)) =
      (-1 : ℂ) ^ (K * (K - 1) / 2) * (Matrix.vandermonde v).det ^ 2 := by
  simp_rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ _), Lagrange.eval_nodal]
  have hsets (i : Fin K) : univ.erase i = {i}ᶜ := by ext j; simp
  simp_rw [hsets]
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => v j - v i)]
  have h (i j : Fin K) : (v i - v j) * (v j - v i) = -1 * (v j - v i) ^ 2 := by ring
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow,
    Finset.prod_pow_eq_pow_sum]
  rw [sum_card_Ioi_fin, Matrix.det_vandermonde]

noncomputable def linWeight (z : ℂ) (K : ℕ) (i : Fin K) : ℂ :=
  -nrm z K / (nodes z K i * (derivative (F z K)).eval (nodes z K i))

theorem hankelLin_factor (z : ℂ) (K : ℕ) :
    hankelLin z K = (Matrix.vandermonde (nodes z K))ᵀ *
      Matrix.diagonal (linWeight z K) * Matrix.vandermonde (nodes z K) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp only [hankelLin, Matrix.of_apply, mLin, sum_Icc_eq_fin, mul_neg,
    Finset.mul_sum, ← Finset.sum_neg_distrib, Matrix.transpose_apply,
    Matrix.vandermonde_apply]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [res, linWeight, nodes, pow_mul, pow_add, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem nodes_injective (hp : 1 < ‖z‖) (K : ℕ) : Function.Injective (nodes z K) := by
  intro i j hij
  have hpow := (pow_right_strictMono₀ hp).injective (show ‖z‖^(i.val+1) = ‖z‖^(j.val+1) by
    simpa only [nodes,norm_pow] using congrArg norm hij)
  exact Fin.ext (by omega)

theorem derivative_F_node_ne_zero (hp : 1 < ‖z‖) (K : ℕ) (i : Fin K) :
    (derivative (F z K)).eval (nodes z K i) ≠ 0 := by
  rw [F_eq_nodal]
  have h := Lagrange.nodalWeight_ne_zero (nodes_injective hp K).injOn (mem_univ i)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ i)] at h
  intro hz
  change (derivative (Lagrange.nodal univ (nodes z K))).eval (nodes z K i) = 0 at hz
  exact h (by rw [hz, _root_.inv_zero])

theorem linWeight_ne_zero (hp : 1 < ‖z‖) (K : ℕ) (i : Fin K) : linWeight z K i ≠ 0 := by
  have hp0 : z ≠ 0 := LambertAlgebraic.norm_base hp
  apply div_ne_zero
  · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hp0))
  · exact mul_ne_zero (pow_ne_zero _ hp0) (derivative_F_node_ne_zero hp K i)

theorem prod_nodes (z : ℂ) (K : ℕ) : ∏ i : Fin K, nodes z K i = z ^ AK K := by
  unfold nodes
  rw [← prod_Icc_eq_fin K (fun a => z ^ a)]
  rw [Finset.prod_pow_eq_pow_sum, sum_Icc_id_eq_AK]

theorem neg_nrm_pow (z : ℂ) (K : ℕ) : (-nrm z K) ^ K = z ^ (AK K * K) := by
  have heven : Even ((K + 1) * K) := by simpa [Nat.mul_comm] using Nat.even_mul_succ_self K
  calc
    (-nrm z K) ^ K = ((-1 : ℂ) ^ (K + 1) * z ^ AK K) ^ K := by
      congr 1
      simp [nrm, pow_succ]
    _ = z ^ (AK K * K) := by
      rw [mul_pow, ← pow_mul, heven.neg_one_pow, one_mul, ← pow_mul]

theorem det_hankelLin_eq (hp : 1 < ‖z‖) (K : ℕ) :
    (hankelLin z K).det = (-1) ^ (K * (K - 1) / 2) * z ^ eK K := by
  by_cases hK : K = 0
  · subst K
    simp [hankelLin, eK, AK]
  have hp0 : z ≠ 0 := LambertAlgebraic.norm_base hp
  have hv0 := Matrix.det_vandermonde_ne_zero_iff.mpr (nodes_injective hp K)
  have hprod : ∏ i : Fin K, (derivative (F z K)).eval (nodes z K i) =
      (-1 : ℂ) ^ (K * (K - 1) / 2) * (Matrix.vandermonde (nodes z K)).det ^ 2 := by
    rw [F_eq_nodal]
    exact prod_derivative_nodal K (nodes z K)
  have hexp : AK K * K = AK K + eK K := by
    unfold eK
    have : K = 1 + (K - 1) := by omega
    nlinarith
  have hsign : ((-1 : ℂ) ^ (K * (K - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hankelLin_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  simp_rw [linWeight, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  rw [Finset.prod_const, card_univ, Fintype.card_fin, prod_nodes, hprod, neg_nrm_pow,
    hexp, pow_add]
  field_simp
  grind

end LambertHeight
