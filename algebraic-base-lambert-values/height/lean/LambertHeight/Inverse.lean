module

public import LambertHeight.Vandermonde

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Matrix LambertAlgebraic QZeta3.Generic
variable {z : ℂ} {K : ℕ}

def rows (z : ℂ) (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ (omitFactor z K (i.val+1)).coeff j.val

theorem member (i : Fin K) : i.val+1 ∈ Icc 1 K := mem_Icc.mpr ⟨by omega,by omega⟩

theorem row_eval (z : ℂ) (i j : Fin K) :
    (rows z K * (vandermonde (nodes z K))ᵀ) i j =
       (omitFactor z K (i.val+1)).eval (nodes z K j) := by
  have ha := member i
  have hi := i.isLt
  have hdeg : (omitFactor z K (i.val+1)).natDegree < K := by
    unfold omitFactor
    apply (natDegree_prod_le _ _).trans_lt
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ ↦ (1:ℕ)) fun u _ ↦ ?_) ?_
    · exact (natDegree_sub_le ..).trans (max_le (by simp) (by
        simpa using natDegree_C_mul_le (z⁻¹^u) (X : ℂ[X])))
    · simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem ha,Nat.card_Icc];omega
  rw [eval_eq_sum_range' hdeg,← Fin.sum_univ_eq_sum_range,Matrix.mul_apply]
  simp only [rows,Matrix.of_apply,transpose_apply,vandermonde_apply]

theorem weight_identity (hz : 1 < ‖z‖) (i : Fin K) :
    (omitFactor z K (i.val+1)).eval (nodes z K i) * linWeight z K i = 1 := by
  have h := derivative_F_node_ne_zero hz K i
  have hn : nodes z K i ≠ 0 := pow_ne_zero _ (norm_base hz)
  have he : (derivative (F z K)).eval (nodes z K i) =
      nrm z K / -(nodes z K i) * (omitFactor z K (i.val+1)).eval (nodes z K i) := by
    rw [split_F z (member i),derivative_mul,eval_add,eval_mul,eval_mul,derivative_sub,
      derivative_X,derivative_C,sub_zero,eval_one,one_mul,eval_sub,eval_X,eval_C,
      nodes,sub_self,zero_mul,add_zero,piece_eq hz (member i),eval_mul,eval_C]
  rw [linWeight]
  field_simp
  rw [he]
  field_simp

theorem row_identity (hz : 1 < ‖z‖) (K : ℕ) :
    rows z K * (vandermonde (nodes z K))ᵀ * diagonal (linWeight z K) = 1 := by
  ext i j
  rw [Matrix.mul_diagonal,row_eval,Matrix.one_apply]
  split_ifs with hij
  · subst j
    exact weight_identity hz i
  · have hm : j.val+1 ∈ (Icc 1 K).erase (i.val+1) :=
      mem_erase.mpr ⟨by intro h;exact hij (Fin.ext (by omega)),member j⟩
    rw [omitFactor,eval_prod,prod_eq_zero hm,zero_mul]
    rw [LambertAlgebraic.factor,eval_sub,eval_one,eval_mul,eval_C,eval_X,nodes,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_base hz)),sub_self]

def inverseGram (z : ℂ) (K : ℕ) := (rows z K)ᵀ * diagonal (linWeight z K) * rows z K

theorem inverse_identity (hz : 1 < ‖z‖) (K : ℕ) :
    inverseGram z K * hankelLin z K = 1 := by
  have h := row_identity hz K
  have ht := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,transpose_one] at ht
  rw [inverseGram,hankelLin_factor,Matrix.mul_assoc _ (rows z K),← Matrix.mul_assoc (rows z K),
    ← Matrix.mul_assoc (rows z K),h,Matrix.one_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at ht
  exact mul_eq_one_comm.mp ht

end LambertHeight
