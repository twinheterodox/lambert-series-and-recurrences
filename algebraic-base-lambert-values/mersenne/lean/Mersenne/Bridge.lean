module

public import Mersenne.Nodes

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open QZeta3.Mix Polynomial Finset
variable {z : ℂ} {K a : ℕ}

theorem W_piece (hz : 1 < ‖z‖) (ha : a ∈ Icc 1 K) :
    W hz K (piece z K a) = (nrm z K / -(z^a)) * (Z z - S z a) := by
  rw [piece_eq hz ha,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,← tail_zero hz a]
  congr 1
  simpa only [mul_one,one_mul,zero_add,l_monomial,mul_comm,tail] using W_omit hz ha 1

theorem W_poly (hz : 1 < ‖z‖) (K : ℕ) (P : ℂ[X]) :
    W hz K P = nrm z K * (momentPolynomial z K P).eval (Z z) := by
  have hf (Q : ℂ[X]) : W hz K (F z K * Q) = nrm z K * Lpoly z Q := by
    rw [F_eq hz K,mul_assoc,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,W_D,LpolyLinear_apply]
  conv_lhs => rw [poly_split hz K P]
  rw [map_add,map_sum,hf]
  unfold momentPolynomial
  rw [eval_sub,eval_C,eval_finsetSum,mul_sub,mul_sum,sub_eq_neg_add,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun a ha ↦ ?_
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,W_piece hz ha,eval_mul,eval_C,
    eval_sub,eval_X,eval_C]
  simp only [div_eq_mul_inv,mul_inv,inv_neg]
  ring

def gram (hz : 1 < ‖z‖) (G : Fin K → ℂ[X]) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun i j ↦ W hz K (G i * G j)

theorem gram_det (hz : 1 < ‖z‖) (G : Fin K → ℂ[X]) (hG : ∀ i, (G i).natDegree < K)
    (hd : (polynomialChange K G).det = 1) :
    (gram hz G).det = (Delta z K).eval (Z z) := by
  have he : (evalRingHom (Z z)).mapMatrix (normalizedGram z K G) = gram hz G := by
    ext i j
    change (C (nrm z K) * momentPolynomial z K (G i*G j)).eval (Z z) = W hz K (G i*G j)
    rw [eval_mul,eval_C,W_poly hz]
  rw [← he,← RingHom.map_det,det_normalizedGram z K G hG,hd,map_one,one_pow,one_mul]
  rfl

theorem monic_change (G : Fin K → ℂ[X]) (hm : ∀ i, (G i).Monic)
    (hd : ∀ i, (G i).natDegree = i.val) : (polynomialChange K G).det = 1 := by
  have ht : (polynomialChange K G).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change (G i).coeff j.val = 0
    exact coeff_eq_zero_of_natDegree_lt (by rw [hd];exact hij)
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply prod_eq_one
  intro i _
  change (G i).coeff i.val = 1
  rw [← hd i]
  exact hm i

end Mersenne
