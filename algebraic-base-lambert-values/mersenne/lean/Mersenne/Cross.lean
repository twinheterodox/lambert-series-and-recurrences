module

public import Mersenne.Relations

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open Polynomial Finset
variable {z : ℂ} {k : ℕ} {P Q : ℂ[X]}

def Represents (z : ℂ) (k : ℕ) (f : ℕ → ℂ) :=
  ∃ A : ℂ[X], A.degree < (k : WithBot ℕ) ∧ ∀ a : ℕ, A.eval (z^a) = f a

theorem Represents.sum {s : Finset ℕ} {f : ℕ → ℕ → ℂ}
    (h : ∀ i ∈ s, Represents z k (f i)) (c : ℕ → ℂ) :
    Represents z k (fun a ↦ ∑ i ∈ s, c i * f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,he⟩ := h i (mem_insert_self ..)
    obtain ⟨B,hB,hf⟩ := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    refine ⟨c i • A + B,(degree_add_le ..).trans_lt
      (max_lt ((degree_smul_le ..).trans_lt hA) hB),fun a ↦ ?_⟩
    rw [eval_add,eval_smul,smul_eq_mul,he,hf]
    simp only [sum_insert hi]

theorem cross_first (z : ℂ) (P Q : ℂ[X]) (a : ℕ) :
    cross z P Q a = ∑ i ∈ P.support, P.coeff i * cross z (X^i) Q a := by
  unfold cross
  conv_lhs =>
    rw [P.as_sum_support_C_mul_X_pow,eval_finsetSum,map_sum,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul,eval_C,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
  ring

theorem cross_second (z : ℂ) (P Q : ℂ[X]) (a : ℕ) :
    cross z P Q a = ∑ j ∈ Q.support, Q.coeff j * cross z P (X^j) a := by
  have h (P Q : ℂ[X]) : cross z P Q a = -cross z Q P a := by unfold cross;ring
  rw [h P Q,cross_first,← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [h P (X^j),mul_neg]

theorem cross_poly (hz : 1 < ‖z‖) (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) :
    Represents z k (cross z P Q) := by
  have ht (i : ℕ) (hi : i ∈ P.support) : Represents z k (cross z (X^i) Q) := by
    have h (j : ℕ) (hj : j ∈ Q.support) : Represents z k (cross z (X^i) (X^j)) :=
      cross_monomials hz k i j ((le_natDegree_of_mem_supp i hi).trans hp)
        ((le_natDegree_of_mem_supp j hj).trans hq)
    rw [show cross z (X^i) Q = _ from funext (cross_second z (X^i) Q)]
    exact Represents.sum h Q.coeff
  rw [show cross z P Q = _ from funext (cross_first z P Q)]
  exact Represents.sum ht P.coeff

theorem cross_zero (hz : 1 < ‖z‖) (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k)
    (h : ∀ a ∈ Icc 1 k, err z a P = 0 ∧ err z a Q = 0) (a : ℕ) :
    P.eval (z^a) * err z a Q = Q.eval (z^a) * err z a P := by
  obtain ⟨A,hd,he⟩ := cross_poly hz hp hq
  have ha : A = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
      (s := Icc 1 k) (distinct_nodes hz).injOn (by simpa [Nat.card_Icc]) ?_
    intro i hi
    rw [he,cross,(h i hi).1,(h i hi).2,mul_zero,mul_zero,sub_self]
  apply sub_eq_zero.mp
  change cross z P Q a = 0
  rw [← he,ha,eval_zero]

end Mersenne
