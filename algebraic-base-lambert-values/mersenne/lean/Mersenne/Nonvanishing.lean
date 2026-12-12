module

public import Mersenne.Limits
public import Mersenne.Moments

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (norm_base inv_small no_root sum_formula Bounded Regular weight weight_bound weight_apply weight_cancel weight_sum)
variable [QZeta3.Mix.Weights]
open Polynomial Finset QZeta3.Mix Filter Topology
variable {z : ℂ} {P Q : ℂ[X]} {h : ℕ}

theorem Related.bound (rel : Related z P Q) (hz : 1 < ‖z‖) (hq : Q ≠ 0)
    (hp : ∀ l < h, LpolyLinear z (X^l*P) = 0) (hn : LpolyLinear z (X^h*P) ≠ 0) :
    Q.natDegree ≤ P.natDegree + h := by
  by_contra! hg
  let d := Q.natDegree - (h+1)
  have hd : P.natDegree ≤ d := by unfold d;omega
  have he : Q.natDegree = d + (h+1) := by unfold d;omega
  have ha := (eval_ratio hz hd).mul (err_limit hz Q)
  rw [mul_zero] at ha
  have hb := (eval_ratio hz (le_refl Q.natDegree)).mul (leading_err hz h hp)
  have hc : Q.coeff Q.natDegree * LpolyLinear z (X^h*P) = 0 := by
    refine tendsto_nhds_unique hb (ha.congr ?_)
    intro a
    rw [he,pow_add,div_mul_eq_mul_div,rel a]
    have hz' := norm_base hz
    field_simp
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hq) hn) hc

theorem delta_frequently (hz : 1 < ‖z‖) (ha : Active z) :
    ∃ᶠ K : ℕ in atTop, (Delta z K).eval (Z z) ≠ 0 := by
  classical
  by_contra hf
  simp only [not_frequently,not_not] at hf
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hf.and (eventually_gt_atTop 0))
  have hex (j : ℕ) : ∃ Q, Defect z (K+j) Q :=
    defect_exists hz (hK _ (Nat.le_add_right K j)).2 (hK _ (Nat.le_add_right K j)).1
  choose Q hq using hex
  have hx := shift_exists hz ha (hq 0).1
  let h := Nat.find hx
  have hn : LpolyLinear z (X^h*Q 0) ≠ 0 := Nat.find_spec hx
  have hp (l : ℕ) (hl : l < h) : LpolyLinear z (X^l*Q 0) = 0 := by
    by_contra ne
    exact (Nat.find_min hx hl) ne
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((leading_err hz h hp).eventually (eventually_ne_nhds hn)).and
      (eventually_ge_atTop 1))
  let j := N + (Q 0).natDegree + h
  have hd := (chain hz Q hq j).bound hz (hq j).1 hp hn
  apply (hq j).1
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero
    (s := Icc N (K+j)) (distinct_nodes hz).injOn ?_ ?_
  · rw [degree_eq_natDegree (hq j).1,Nat.card_Icc]
    exact_mod_cast (show (Q j).natDegree < K+j+1-N by unfold j at hd ⊢;omega)
  intro a ha
  obtain ⟨ha,hb⟩ := mem_Icc.mp ha
  have hc : (z^a)^(h+1) * err z a (Q 0) ≠ 0 := (hN a ha).1
  have he := chain hz Q hq j a
  rw [(hq j).2.2 a (mem_Icc.mpr ⟨(hN a ha).2,hb⟩),mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (right_ne_zero_of_mul hc)

end Mersenne
