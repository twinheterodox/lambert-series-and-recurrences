module

public import Mersenne.Cross

/- The kernel construction is adapted from QZeta3.NonvanishingAlgebra,
   here over the complex numbers with the normalized functional. -/
@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open Polynomial Finset QZeta3.Mix Filter
variable {z : ℂ} {K : ℕ} {P Q R : ℂ[X]}

/-- A singular moment matrix supplies a nonzero orthogonal polynomial with
the exact degree bound needed in the interpolation argument. -/
theorem exists_orthogonal_polynomial {n : ℕ} (hn : 0 < n)
    (L : ℂ[X] →ₗ[ℂ] ℂ)
    (hdet : (Matrix.of fun i j : Fin n => L (Polynomial.X ^ (i.val + j.val))).det = 0) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ Q.natDegree < n ∧
      ∀ j : Fin n, L (Polynomial.X ^ j.val * Q) = 0 := by
  classical
  obtain ⟨v, hv, hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let Q : ℂ[X] := ∑ i : Fin n, v i • Polynomial.X ^ i.val
  have hcoeff : ∀ i : Fin n, Q.coeff i.val = v i := by
    intro i
    simp [Q, Polynomial.coeff_X_pow, ← Fin.ext_iff]
  have hQ : Q ≠ 0 := by
    intro h
    apply hv
    ext i
    simpa [h] using (hcoeff i).symm
  have hdegree : Q.natDegree ≤ n - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply (Polynomial.natDegree_smul_le (v i) (Polynomial.X ^ i.val)).trans
    simp only [Polynomial.natDegree_X_pow]
    omega
  refine ⟨Q, hQ, by omega, ?_⟩
  intro j
  have hterm : ∀ i : Fin n, (Polynomial.X : ℂ[X]) ^ j.val *
      (v i • Polynomial.X ^ i.val) = v i • Polynomial.X ^ (j.val + i.val) := by
    intro i
    rw [mul_smul_comm, pow_add]
  have hkernelj := congrFun hkernel j
  simpa [Q, Finset.mul_sum, hterm, map_sum, map_smul, Matrix.mulVec,
    dotProduct, mul_comm] using hkernelj

def Defect (z : ℂ) (K : ℕ) (Q : ℂ[X]) :=
  Q ≠ 0 ∧ Q.natDegree < K ∧ ∀ a ∈ Icc 1 K, err z a Q = 0

theorem defect_exists (hz : 1 < ‖z‖) (hk : 0 < K) (h : (Delta z K).eval (Z z) = 0) :
    ∃ Q, Defect z K Q := by
  have hg := gram_det hz (fun i : Fin K ↦ X^i.val) (fun i ↦ by simp)
    (monic_change _ (fun i ↦ monic_X_pow _) (fun i ↦ natDegree_X_pow _))
  rw [h] at hg
  simp only [gram,← pow_add] at hg
  obtain ⟨Q,hQ,hd,he⟩ := exists_orthogonal_polynomial hk _ hg
  refine ⟨Q,hQ,hd,fun a ha ↦ ?_⟩
  have hdeg : (omitFactor z K a).natDegree < K := by
    unfold omitFactor
    apply (natDegree_prod_le _ _).trans_lt
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ ↦ (1:ℕ)) fun i _ ↦ ?_) ?_
    · exact (natDegree_sub_le ..).trans (max_le (by simp) (by
        simpa using natDegree_C_mul_le (z⁻¹^i) (X : ℂ[X])))
    · simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem ha,Nat.card_Icc];omega
  rw [err_omit hz ha,(omitFactor z K a).as_sum_support_C_mul_X_pow,sum_mul,map_sum]
  suffices hsum : (∑ i ∈ (omitFactor z K a).support,
      W hz K (C ((omitFactor z K a).coeff i) * X^i * Q)) = 0 by rw [hsum,zero_div]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [mul_assoc,← Polynomial.smul_eq_C_mul,map_smul,he ⟨i,(le_natDegree_of_mem_supp i hi).trans_lt hdeg⟩,smul_zero]

theorem eval_ne (hz : 1 < ‖z‖) (hp : P ≠ 0) :
    ∀ᶠ a : ℕ in atTop, P.eval (z^a) ≠ 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact (distinct_nodes hz).tendsto_cofinite.eventually (eventually_eval_ne_zero_cofinite hp)

def Related (z : ℂ) (P Q : ℂ[X]) :=
  ∀ a : ℕ, P.eval (z^a) * err z a Q = Q.eval (z^a) * err z a P

theorem Related.trans (h : Related z P Q) (g : Related z Q R) (hz : 1 < ‖z‖) (hq : Q ≠ 0) :
    Related z P R := by
  obtain ⟨A,_,he⟩ := cross_poly hz (le_max_left P.natDegree R.natDegree) (le_max_right ..)
  have ha : A = 0 := by
    by_contra hn
    obtain ⟨a,hi,hj⟩ := ((eval_ne hz hn).and (eval_ne hz hq)).exists
    apply hi
    rw [he,cross,sub_eq_zero]
    apply mul_left_cancel₀ hj
    rw [mul_left_comm, g a, mul_left_comm (P.eval _), h a,mul_left_comm]
  intro a
  exact sub_eq_zero.mp ((he a).symm.trans (by simp [ha]))

theorem chain (hz : 1 < ‖z‖) (Q : ℕ → ℂ[X]) (hq : ∀ j, Defect z (K+j) (Q j)) (j : ℕ) :
    Related z (Q 0) (Q j) := by
  induction j with
  | zero => exact fun _ ↦ rfl
  | succ j ih =>
    apply ih.trans _ hz (hq j).1
    apply cross_zero (k := K+j) hz (hq j).2.1.le (by have := (hq (j+1)).2.1;omega)
    exact fun a ha ↦ ⟨(hq j).2.2 a ha,(hq _).2.2 a (by have := mem_Icc.mp ha;exact mem_Icc.mpr (by omega))⟩

end Mersenne
