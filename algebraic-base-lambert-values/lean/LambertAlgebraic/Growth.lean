module

public import LambertAlgebraic.Shrink
public import LambertAlgebraic.Disk
public import LambertAlgebraic.Nonvanishing

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Finset Filter Topology
variable {f g : ℕ → ℂ} {a b : ℝ} {z : ℂ}

def gain (z : ℂ) := (107/192 - 1/2 - 1/9)*Real.log ‖z‖

theorem gain_neg (hz : 1 < ‖z‖) : gain z < 0 :=
  mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos hz)

theorem small (hz : 1 < ‖z‖) : Growth (fun K ↦ auxiliary K z (Z z)) (gain z) := by
  obtain ⟨c,hc⟩ := cost_bound hz
  let A := 2 * budget z ^ 4
  have ha : 0 < A := by have := budget_ge z;unfold A;positivity
  have hp : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (norm_base hz))
  refine ⟨c,Real.log A + Real.log ‖z‖,fun K hK ↦ ?_⟩
  dsimp only
  rw [auxiliary_eq K hz,norm_mul]
  refine (mul_le_mul_of_nonneg_left (delta_shrink hz hK) (norm_nonneg _)).trans ?_
  have hm := norm_pos_iff.mpr (mult_ne hz K)
  change ‖multiplier K z‖ * (A^(K^2)*‖z⁻¹‖^(QZeta3.bK K)) ≤ _
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hm.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,norm_inv,Real.log_inv]
  push_cast
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hr := Real.log_pos hz
  unfold gain exponent
  linarith [hc K hK z rfl,mul_le_mul_of_nonneg_right (QZeta3.bK_ge K) hr.le,
    mul_le_mul_of_nonneg_right (show (K:ℝ)/9 ≤ K^2 by nlinarith) hr.le]

theorem small_frequently (hz : 1 < ‖z‖) :
    ∃ᶠ K : ℕ in atTop, auxiliary K z (Z z) ≠ 0 := by
  apply (delta_frequently hz).mono
  intro K h
  rw [auxiliary_eq K hz]
  exact mul_ne_zero (mult_ne hz K) h

theorem Growth.weaken (h : Growth f a) (hab : a ≤ b) : Growth f b := by
  obtain ⟨c,d,h⟩ := h
  refine ⟨c,d,fun K hK ↦ (h K hK).trans (Real.exp_le_exp.mpr ?_)⟩
  unfold exponent
  linarith [mul_le_mul_of_nonneg_right hab (show 0 ≤ (K:ℝ)^3 by positivity)]

theorem Growth.mul (h : Growth f a) (k : Growth g b) :
    Growth (fun K ↦ f K * g K) (a+b) := by
  obtain ⟨c,d,h⟩ := h
  obtain ⟨u,v,k⟩ := k
  refine ⟨c+u,d+v,fun K hK ↦ ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (h K hK) (k K hK) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add];congr 1;unfold exponent;ring

theorem Growth.power (x : ℂ) : Growth (fun K ↦ x^K) 0 := by
  refine ⟨0,‖x‖,fun K hK ↦ ?_⟩
  rw [norm_pow,exponent,zero_mul,zero_mul,zero_mul,add_zero,zero_add]
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  apply (pow_le_pow_left₀ (norm_nonneg x) (show ‖x‖ ≤ Real.exp ‖x‖ by linarith [Real.add_one_le_exp ‖x‖]) K).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)

theorem Growth.prod {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, Growth (F i) a) :
    Growth (fun K ↦ ∏ i ∈ s, F i K) (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,0,fun _ _ ↦ by simp [exponent]⟩
  | @insert i s hi ih =>
    have ht := (h i (mem_insert_self ..)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))
    simpa only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm a] using ht

theorem Growth.decays (h : Growth f a) (ha : a < 0) : ∀ᶠ K in atTop, ‖f K‖ < 1 := by
  obtain ⟨c,d,h⟩ := h
  have hl (n : ℕ) : Tendsto (fun K : ℕ ↦ Real.log K ^ n / (K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n
      one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := ((hl 1).const_mul c).add ((hl 0).const_mul d)
  simp only [pow_one,pow_zero,mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (neg_pos.mpr ha)),eventually_ge_atTop 2] with K he hk
  refine (h K hk).trans_lt (Real.exp_lt_one_iff.mpr ?_)
  have hp : (0:ℝ) < K := by positivity
  have hg := mul_lt_mul_of_pos_right he (pow_pos hp 3)
  unfold exponent
  field_simp at hg
  nlinarith [mul_neg_of_neg_of_pos (show a*(K:ℝ)+c*Real.log K+d < 0 by linarith) (pow_pos hp 2)]

end LambertAlgebraic
