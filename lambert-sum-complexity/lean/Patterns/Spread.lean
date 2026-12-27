module
public import Patterns.Launch

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open E257 Finish Real

theorem spread {e β : ℝ} (he : 0 < e) (h : e < β) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ)+1 ≤ log K →
      (exp ((K:ℝ)^e)+1)^(s+5) ≤ exp ((K:ℝ)^β/8) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (sub_pos.mpr h)).def (by norm_num : (0:ℝ)<1/100)),
    eventually_ge_atTop (1:ℕ)] with K hk hK
  have hk1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk0 : (0:ℝ) < K := by linarith
  rw [Real.norm_of_nonneg (log_nonneg hk1),Real.norm_of_nonneg (rpow_nonneg hk0.le _),
    Real.rpow_sub hk0] at hk
  have hr : 1 ≤ (K:ℝ)^e := one_le_rpow hk1 he.le
  have h2 : exp ((K:ℝ)^e)+1 ≤ exp (2*(K:ℝ)^e) := by
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp ((K:ℝ)^e)]
  intro s hs
  refine (pow_le_pow_left₀ (by positivity) h2 _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  rw [← mul_div_assoc,le_div_iff₀ (by linarith)] at hk
  linarith [mul_le_mul_of_nonneg_right
    (show (s:ℝ)+5 ≤ 5*log K by linarith [(Nat.cast_nonneg (α:=ℝ) s)]) (by linarith : 0 ≤ (K:ℝ)^e),
    rpow_nonneg hk0.le β]

theorem zones {γ e β : ℝ} (hg : 0 < γ) (he : 0 < e) (heβ : e < β) (hb : β < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ X : ℝ, exp (exp K) ≤ X → ∀ B : Finset ℕ,
      Windows K (up e K) (scale γ β K X B) ∧
        (exp ((K:ℝ)^β)+1)^(⌊γ*√(log K)⌋₊+5) ≤ exp ((K:ℝ)/8) := by
  filter_upwards [spread he heβ,spread (he.trans heβ) hb,Box.stages_le hg,
    Box.sep_power hb (by norm_num : (0:ℝ)<16),eventually_ge_atTop (1:ℕ)] with K h1 h2 h3 h4 hk
  intro X hX B
  let s := ⌊γ*√(log K)⌋₊
  let U := exp ((K:ℝ)^β)
  have hu : 0 < U := exp_pos _
  have hu1 : 1 ≤ U := one_le_exp (by positivity)
  have hk1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hsl := (h3 s (Nat.floor_le (mul_nonneg hg.le (sqrt_nonneg _)))).2
  specialize h2 s hsl
  rw [rpow_one] at h2 h4
  have h8 : U^8 ≤ exp ((K:ℝ)/2) := by
    unfold U
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have hx := (exp_pos _).trans_le hX
  have hl : log (X ^ (1 / U)) = log X/U := by rw [Real.log_rpow hx]; ring
  refine ⟨⟨Real.rpow_pos_of_pos hx _,?_,?_,?_,h8,?_⟩,h2⟩
  · change exp ((K:ℝ)/2) ≤ log (X ^ (1 / U))
    rw [hl,le_div_iff₀ hu]
    calc
      _ ≤ exp ((K:ℝ)/2)*exp ((K:ℝ)/2) := mul_le_mul_of_nonneg_left
        ((le_self_pow₀ hu1 (by decide : 8 ≠ 0)).trans h8) (exp_pos _).le
      _ = exp K := by rw [← exp_add,add_halves]
      _ ≤ log X := (le_log_iff_exp_le hx).mpr hX
  · change X = exp (U * log (X ^ (1 / U)))
    rw [hl,mul_div_cancel₀ _ hu.ne',exp_log hx]
  · change s ≤ K
    exact_mod_cast (show (s:ℝ) ≤ K by linarith [log_le_self (by positivity : (0:ℝ) ≤ K)])
  · let V := exp ((K:ℝ)^e)+1
    have hv : 2 ≤ V := by unfold V; linarith [one_le_exp (by positivity : 0 ≤ (K:ℝ)^e)]
    have hpow : 4 ≤ V^4 :=
      (by norm_num : (4:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hv _)
    have hceil : (up e K:ℝ) ≤ V := (Nat.ceil_lt_add_one (exp_pos _).le).le
    calc
      _ ≤ V^4 * V^(s+1) := mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hceil _)
        (by positivity) (by linarith)
      _ = V^(s+5) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := (h1 s hsl).trans (exp_le_exp.mpr (by linarith [rpow_nonneg (by positivity : (0:ℝ) ≤ K) β]))

end Layer

end Patterns
