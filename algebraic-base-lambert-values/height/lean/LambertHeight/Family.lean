module

public import LambertHeight.Quadratic

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Real LambertAlgebraic IntermediateField

def larger (m : ℕ) : ℝ := (m + sqrt ((m:ℝ)^2-8))/4

theorem family_irreducible {m : ℕ} (hm : 129 ≤ m) :
    Irreducible ((quadratic 2 m 1).map (algebraMap ℤ ℚ)) := by
  apply quadratic_irreducible (by decide)
  intro x hx
  norm_num at hx
  have hs : IsSquare ((↑(m^2-8:ℕ)):ℚ) := by
    refine ⟨4*x-m,?_⟩
    rw [Nat.cast_sub (by nlinarith : 8 ≤ m^2), Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  obtain ⟨n,hn⟩ := Rat.isSquare_natCast_iff.mp hs
  have hn' : n < m := by
    by_contra! h
    have he := Nat.mul_le_mul h h
    rw [← hn,← sq] at he
    have h1 : 8 ≤ m^2 := by nlinarith
    omega
  have : (n+1)^2 ≤ m^2 := Nat.pow_le_pow_left hn' 2
  have h : m^2 = n*n+8 := by
    have : 8 ≤ m^2 := by nlinarith
    omega
  nlinarith

theorem larger_spec {m : ℕ} (hm : 129 ≤ m) :
    64 < larger m ∧ 2*(larger m)^2-m*larger m+1 = 0 := by
  have hh : (129:ℝ) ≤ m := by exact_mod_cast hm
  have hs := sq_sqrt (show 0 ≤ (m:ℝ)^2-8 by nlinarith)
  have hn := sqrt_nonneg ((m:ℝ)^2-8)
  have ht : 127 < sqrt ((m:ℝ)^2-8) := by nlinarith
  unfold larger
  constructor <;> nlinarith

/-- The nonintegral family immediately following Corollary 1.2. -/
theorem family_exclusion (m : ℕ) (hm : 129 ≤ m) :
    Z (larger m) ∉ ℚ⟮(larger m:ℂ)⟯ := by
  obtain ⟨hx,he⟩ := larger_spec hm
  have hx' : 1 < larger m := by linarith
  have h0 : 0 < larger m := by linarith
  let y := 1 / (2*larger m)
  have hy : 0 < y := by unfold y;positivity
  have hy' : y < 1 := (div_lt_one (by positivity : 0 < 2*larger m)).mpr (by linarith)
  have hf := family_irreducible hm
  have hv : 2*(larger m*y) = 1 := by unfold y;field_simp
  have hs : 2*(larger m+y) = (m:ℝ) := by
    apply mul_right_cancel₀ h0.ne'
    nlinarith
  have ht : measure (quadratic 2 m 1) = 2*larger m := by
    rw [quadratic_measure (by decide) hf (show larger m ≠ y by linarith)
      (by simpa using hs) (by simpa using hv),abs_of_pos h0,abs_of_pos hy,
      max_eq_right hx'.le,max_eq_left hy'.le]
    norm_num
  apply exclusion _ _ hf
  · rw [quadratic_eval]
    push_cast
    simpa using congrArg (fun v : ℝ ↦ (v:ℂ)) he
  · rw [Complex.norm_real,Real.norm_of_nonneg h0.le]
    exact hx'
  · apply seven_sixths hx'
    · rw [ht]
      apply power_test (by positivity) h0
      rw [mul_pow,pow_succ (larger m) 6,mul_comm _ (larger m)]
      exact mul_lt_mul_of_pos_right (by norm_num;exact hx) (by positivity)
    · rw [ht];positivity

end LambertHeight
