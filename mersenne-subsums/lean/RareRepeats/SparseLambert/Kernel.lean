module

public import RareRepeats.SparseLambert.Definitions

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset Filter

theorem mass_pos (a : ℕ → ℤ) (e : ℕ) : 0 ≤ mass a e := by unfold mass; positivity

theorem kernel_zero (b n : ℕ) : kernel b 0 n = 0 := by simp [kernel]

theorem power (b e : ℕ) (hb : 2 ≤ b) (he : 0 < e) : 2 ≤ (b:ℝ)^e := by
  exact (by exact_mod_cast hb : (2:ℝ) ≤ b).trans (le_self_pow₀ (by exact_mod_cast
    (show 1 ≤ b by omega)) he.ne')

theorem nonnegative (b e n : ℕ) (hb : 2 ≤ b) : 0 ≤ kernel b e n := by
  by_cases he : e = 0
  · simp [he,kernel_zero]
  exact div_nonneg (by positivity) (by linarith [power b e hb (by omega)])

theorem scaled (b e n : ℕ) (hb : 2 ≤ b) (he : 0 < e) :
    1 ≤ kernel b e n * b^(e-n%e) ∧ kernel b e n * b^(e-n%e) ≤ 2 := by
  have h := power b e hb he
  have hd : (0:ℝ) < (b:ℝ)^e - 1 := by linarith
  rw [kernel, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le (Nat.mod_lt n he).le]
  exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩

theorem elementary (b e n : ℕ) (hb : 2 ≤ b) :
    (e:ℝ) * kernel b e n ≤ 2 * (b:ℝ)^n := by
  by_cases he : e = 0
  · simp [he]
  have h := power b e hb (by omega)
  have h' : (e:ℝ) ≤ (b:ℝ)^e := by
    exact_mod_cast (Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hb e)
  have hx : (b:ℝ)^(n%e) ≤ (b:ℝ)^n :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (Nat.mod_le n e)
  rw [kernel, ← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : (0:ℝ) < (b:ℝ)^e - 1)).mpr
  calc
    _ ≤ (2*((b:ℝ)^e-1)) * (b:ℝ)^n := by gcongr <;> linarith
    _ = _ := by ring

theorem term_abs (b : ℕ) (a : ℕ → ℤ) (n e : ℕ) (hb : 2 ≤ b) :
    |term b a n e| = mass a e * (e * kernel b e n) := by
  by_cases he : e = 0
  · simp [term, he, kernel_zero]
  rw [term, abs_mul, abs_of_nonneg (nonnegative b e n hb), mass]
  field_simp

theorem convergence (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) (n : ℕ) :
    Summable (term b a n) := by
  refine Summable.of_norm_bounded (g := fun e => mass a e * (2 * (b:ℝ)^n))
    (ha.mul_right _) fun e => ?_
  rw [Real.norm_eq_abs, term_abs b a n e hb]
  exact mul_le_mul_of_nonneg_left (elementary b e n hb) (mass_pos a e)

end SparseLambert
