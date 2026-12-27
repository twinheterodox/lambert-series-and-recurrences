module
public import Subsum.Rare

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {α : Type*} {S : Finset α} {m N L v h : ℕ} {f : α → ℕ → ℝ}

theorem small_test (hp : 1 ≤ h) (hl : L = 120*h) (hn : N ≤ 2^h)
    (hc : clean S f m L v L) (hv : m < v) (hm : 5*L ≤ m) (hv' : v ≤ N) :
    (#(S.filter fun a => Bad m N L v L (f a)):ℝ) ≤ (#S:ℝ) * u (12*h) := by
  rw [← sum_flag]
  refine (rare hc hv hm le_rfl N).trans ?_
  rw [mul_assoc,mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn' : (N:ℝ) ≤ 2^h := by exact_mod_cast hn
  have ha : (2:ℝ) ≤ 2^h := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  have hx : 128*(N+2:ℝ) ≤ 2^(8+h) := by rw [pow_add]; linarith
  have hv'' : (v:ℝ)^18 ≤ 2^(h*18) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hv').trans hn') _
  have hd : decay L ≤ u (40*h) := by
    rw [decay,hl,show 120*h=3*(40*h) by omega,pow_mul,u,← one_pow (40*h) (M:=ℝ),← div_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hb := mul_le_mul (mul_le_mul hx hv'' (by positivity) (by positivity)) hd
    (decay_pos L).le (by positivity)
  rw [← mul_assoc]
  rw [← mul_assoc]
  refine hb.trans ?_
  rw [← pow_add,u,u,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_one,one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Subsum
