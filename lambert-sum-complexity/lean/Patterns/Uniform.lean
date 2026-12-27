module
public import Patterns.Progressions

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
open Real E257 E257.Sieve

theorem log_bound : ∀ᶠ j : ℕ in atTop, 2 ≤ j ∧ log ((j:ℝ)+2) ≤ (1/100)*√((j:ℝ)+2) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).def
    (by norm_num : (0:ℝ)<1/100))] with j hj h
  simp only [Real.norm_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ j+2)),
    Real.norm_of_nonneg (sqrt_nonneg _),← Real.sqrt_eq_rpow] at h
  exact ⟨hj,h⟩

theorem late_bound : ∀ᶠ j : ℕ in atTop, ∀ t : ℕ, 0 < t → t ≤ j →
    (↑(((t+2)^2)^Ω (obstacle t) : ℕ) : ℝ) ≤ exp (j/16) := by
  filter_upwards [log_bound] with j hj
  intro t ht htj
  let r := Ω (obstacle t)
  have h2 : 2^r ≤ (j+2)^5 := by
    refine (pow_Ω (by unfold obstacle; positivity)).trans ?_
    unfold obstacle
    rw [show (j+2)^5 = (j+2)*(j+2)^2*(j+2)^2 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by nlinarith)) (by nlinarith)
  have hl := log_le_log (by positivity) (show (2:ℝ)^r ≤ ((j:ℝ)+2)^5 by exact_mod_cast h2)
  rw [log_pow,log_pow] at hl
  have hr : (r:ℝ) ≤ 10*log ((j:ℝ)+2) := by
    norm_num at hl
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) r]
  have h0 : 0 ≤ log ((j:ℝ)+2) := log_nonneg (by linarith)
  have h1 : (2:ℝ) ≤ j := by exact_mod_cast hj.1
  push_cast
  refine le_trans (b:=(((j:ℝ)+2)^2)^r) (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right htj 2) _) _) ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow,log_pow,log_exp]
  norm_num
  have hs := pow_le_pow_left₀ h0 hj.2 2
  rw [mul_pow,sq_sqrt (by positivity)] at hs
  nlinarith [mul_le_mul_of_nonneg_right hr h0]

theorem depth_exp {t : ℝ} {j : ℕ} (ht : 1 < t) (hj : depth t < j) :
    t^2 ≤ exp ((j:ℝ)/16) := by
  have h : 100*log t ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj.le)
  rw [← exp_log (show 0 < t^2 by positivity),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem tau_sum {a W : ℕ} (S : Finset ℕ) :
    ∑ x ∈ S, tau (val a W x) ≤ tau (Nat.gcd a W) * ∑ x ∈ S, tau (quotient a W x) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  conv_lhs => rw [val_factor]
  exact tau_mul _ _

theorem mean {S : Finset ℕ} {t : ℝ} {W n a j : ℕ}
    (hc : Column S t 1 n W (fun _ j => a+j)) (ht : 1 < t)
    (hj : 0 < j) (hg : (Nat.gcd (a+j) W:ℝ) ≤ exp ((j:ℝ)/16))
    (hm : ∀ x ∈ S, (val a W x:ℝ) ≤ 2*exp t) :
    ∑ x ∈ S, tau (val a W x+j) ≤ major j * S.card := by
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  by_cases h : (j:ℝ) ≤ exp t
  · have he (x : ℕ) : val a W x + j = val (a+j) W x := by unfold Sieve.val; omega
    have hb : Bounded S t (a+j) W := by
      intro x hx
      rw [← he,Nat.cast_add]
      exact ⟨by omega,by linarith [hm x hx]⟩
    simp_rw [he]
    have h0 : 0 ≤ tau (Nat.gcd (a+j) W) := by unfold tau; positivity
    have hne : 0 ≤ (S.card:ℝ) := by positivity
    have he' := (tau_le_self _).trans hg
    refine (tau_sum S).trans ?_
    by_cases hshort : j ≤ depth t
    · refine (mul_le_mul_of_nonneg_left (hc.short 0 j hj hshort hb) h0).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hne
      refine (mul_le_mul he' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 he' 2)
        (by unfold meanBound; positivity)) (by unfold meanBound; positivity) (by positivity)).trans ?_
      rw [show exp ((j:ℝ)/16) * (meanBound 1 j * exp ((j:ℝ)/16)^2) =
        meanBound 1 j * exp ((j:ℝ)/16)^3 by ring,← exp_nat_mul,major]
      apply mul_le_mul _ (exp_le_exp.mpr (by norm_num; linarith)) (exp_pos _).le (by positivity)
      unfold meanBound
      rw [Nat.cast_one,one_pow,mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 10 ≤ 13)) (by norm_num)
    · refine (mul_le_mul_of_nonneg_left (hc.mean 0 j hb) h0).trans ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hne
      refine (mul_le_mul he' (mul_le_mul_of_nonneg_left (depth_exp ht (lt_of_not_ge hshort))
        (by norm_num : (0:ℝ) ≤ 132)) (by positivity) (by positivity)).trans ?_
      rw [mul_left_comm,← exp_add,major]
      exact mul_le_mul (by linarith [show (1:ℝ) ≤ (j:ℝ)^13 from one_le_pow₀ h1])
        (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
  · have hs : ∑ _x ∈ S, major j = major j * S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [← hs]
    refine sum_le_sum fun x hx => (tau_le_self _).trans ?_
    rw [Nat.cast_add]
    refine le_trans ?_ (major_large hj)
    linarith [hm x hx,le_self_pow₀ h1 (by decide : (13:ℕ) ≠ 0)]

end Switch

end Patterns
