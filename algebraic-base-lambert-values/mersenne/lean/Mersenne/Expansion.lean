module

public import Mersenne.Basic
public import Mersenne.Limits

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3.Mix Polynomial Finset Filter Topology
open LambertAlgebraic (norm_base inv_small no_root)
set_option linter.concreteInstances false
variable {z : ℂ}

theorem convergence (hz : 1 < ‖z‖) {j : ℕ} (hj : 0 < j) :
    Summable (fun n : ℕ ↦ ((z^(n+1)-1)^j)⁻¹) := by
  have ht := inv_small hz
  have hs := summable_geometric_of_lt_one (pow_nonneg (norm_nonneg _) j)
    (pow_lt_one₀ (norm_nonneg _) ht hj.ne')
  apply Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr hs).div_const
    ((1-‖z⁻¹‖)^j))
  intro n
  have he : (z^(n+1)-1)⁻¹ = (z⁻¹)^(n+1) / (1-(z⁻¹)^(n+1)) := by
    have hn := norm_base hz
    rw [inv_pow,show 1-(z^(n+1))⁻¹ = (z^(n+1)-1)/z^(n+1) by field_simp]
    field_simp
  rw [← inv_pow,he,norm_pow,norm_div,norm_pow,div_pow,pow_right_comm]
  refine div_le_div_of_nonneg_left (by positivity) (pow_pos (sub_pos.mpr ht) _) ?_
  have h := norm_sub_norm_le (1:ℂ) ((z⁻¹)^(n+1))
  rw [norm_one,norm_pow] at h
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht.le)
    ((sub_le_sub_left (pow_le_of_le_one (norm_nonneg _) ht.le (by omega : n+1 ≠ 0)) _).trans h) j

variable [Weights]

theorem partial_limit (hz : 1 < ‖z‖) : Tendsto (S z) atTop (𝓝 (Z z)) := by
  have h := tendsto_const_nhds (x := Z z) |>.sub (err_limit_pow hz 1)
  rw [sub_zero] at h
  apply h.congr
  intro a
  have e := tail_step hz 0 a
  rw [tail_zero hz,mu,ite_eq_left rfl,zero_add,inv_pow,mul_comm,← div_eq_mul_inv] at e
  rw [err_pow,← e];ring

theorem expansion (hz : 1 < ‖z‖) :
    Z z = aeval z Weights.u * M z 1 +
      aeval z Weights.v * (M z 1 + M z 2) +
      aeval z Weights.w * (M z 1 + 3*M z 2 + 2*M z 3) := by
  have hs (i : ℕ) (hi : 0 < i) :
      HasSum (fun n : ℕ ↦ ((z^(n+1)-1)^i)⁻¹) (M z i) := (convergence hz hi).hasSum
  have h₁ := hs 1 (by decide)
  have h₂ := hs 2 (by decide)
  have h₃ := hs 3 (by decide)
  have h := ((h₁.mul_left (aeval z Weights.u)).add
    ((h₁.add h₂).mul_left (aeval z Weights.v))).add
    (((h₁.add (h₂.mul_left 3)).add (h₃.mul_left 2)).mul_left (aeval z Weights.w))
  apply tendsto_nhds_unique (partial_limit hz)
  apply h.tendsto_sum_nat.congr
  intro a
  induction a with
  | zero => simp [S]
  | succ a ih =>
    unfold S at ih ⊢
    rw [sum_range_succ,ih,sum_Icc_succ_top (by omega : 1 ≤ a+1)]
    congr 1
    have hn := sub_ne_zero.mpr (no_root hz (show 0 < a+1 by omega))
    unfold numerator
    field_simp
    ring

end Mersenne
