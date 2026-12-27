module
public import Subsum.Dominates

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

variable {a x C : ℝ} {p N Z : ℕ} {K : MatrixN}

theorem small_tail (ha : 0 < a) (hc : 0 < C) (Y : ℕ) :
    ∃ Z > Y, ∀ N, ∑ d ∈ Ioc Z N, W (a+1) d ≤ 1/C := by
  have h : Summable (W (a+1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  obtain ⟨S,hs⟩ := summable_iff_vanishing_norm.mp h (1/C) (by positivity)
  refine ⟨S.sup id + Y + 1,by omega,fun N => ?_⟩
  refine (Real.le_norm_self _).trans (hs _ (disjoint_left.mpr ?_)).le
  intro d hd hi
  have hh : d ≤ S.sup id := le_sup (f:=id) hi
  have := (mem_Ioc.mp hd).1
  omega

theorem ctrl_branch (hp : 0 < p) (e : ℕ) (h : Control K C) (hc : 0 < C)
    (hs : ∑ d ∈ Ioc Z N, W (a+1) d ≤ 1/C) :
    Control (branch N Z a p e K) 4 := by
  have hh : Control (pull N p 1 e diag) 2 := by
    simpa using ctrl_pull hp Nat.one_pos N e ctrl_diag
  have ht : Control (blend (Ioc Z N) (W a) (fun d => pull N p d e K)) 2 := by
    refine (ctrl_blend (c:=fun d => 2*C/d) (fun i _ => W_nn a i) (fun i hi =>
      ctrl_pull hp (Nat.zero_lt_of_lt (mem_Ioc.mp hi).1) N e h)).increase ?_
    have he (d) (hd : d ∈ Ioc Z N) : W a d * (2*C/d) = W (a+1) d * (2*C) := by
      have hdp : 0 < d := Nat.zero_lt_of_lt (mem_Ioc.mp hd).1
      rw [W,W,Real.rpow_add_one (by positivity : (d:ℝ) ≠ 0)]
      ring
    rw [sum_congr rfl he,← sum_mul]
    exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 2*C)).trans_eq (by field_simp)
  exact (hh.add ht).increase (by norm_num)

theorem threshold (ha : 0 < a) (hx : 0 ≤ x) (hx' : x < 1) (Y : ℕ) :
    ∃ Z > Y, ∃ C > (0:ℝ), ∀ N k, Control (forest N Y Z a x k) C := by
  obtain ⟨P,hP,hp⟩ := smooth_bound ha Y
  have hq : Summable (W 2) := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  let Q := (∑' q, W 2 q)+1
  have hQ : 0 < Q := by unfold Q; exact add_pos_of_nonneg_of_pos (tsum_nonneg (W_nn 2)) one_pos
  let R := (1-x)⁻¹
  have hR : 0 < R := inv_pos.mpr (by linarith)
  let C := P*(Q*(R*4))
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨Z,hZ,hz⟩ := small_tail ha hC Y
  refine ⟨Z,hZ,C,hC,fun N k => ?_⟩
  induction k with
  | zero =>
    refine ⟨fun _ _ => le_rfl,hC.le,?_⟩
    intro F A hf T
    have hh := mul_nonneg hC.le hf.pos
    exact ⟨fun v => by simp [total,forest],hh,fun V => by
      simp only [total,forest,zero_mul,sum_const_zero]; positivity⟩
  | succ k ih =>
    have hs : ∑ q ∈ Icc 1 N, W 2 q ≤ Q :=
      (hq.sum_le_tsum _ (fun i _ => W_nn ..)).trans (le_add_of_nonneg_right zero_le_one)
    have hr : ∑ e ∈ range (N+1), x^e ≤ R :=
      ((hasSum_geometric_of_lt_one hx hx').summable.sum_le_tsum _
        (fun _ _ => pow_nonneg hx _)).trans_eq (hasSum_geometric_of_lt_one hx hx').tsum_eq
    rw [forest]
    refine ctrl_mix (C:=Q*(R*4)) (fun _ _ => W_nn ..) (fun p hp' => ?_) (by positivity) (hp N)
    refine ctrl_mix (C:=R*4) (fun _ _ => W_nn ..) (fun q hq' => ?_) (by positivity) hs
    exact ctrl_mix (fun _ _ => pow_nonneg hx _) (fun e _ => ctrl_branch
      (Nat.mul_pos (mem_filter.mp hp').2.pos (mem_Icc.mp hq').1) e ih hC (hz N))
      (by norm_num) hr

end Subsum
