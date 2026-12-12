module

public import LucasU.Unit

@[expose] public section
namespace LucasU

/-- The trace of the kth power of the dominant unit, computed in the integers. -/
def powerTrace (a : ℕ) (E : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | k+2 => a * powerTrace a E (k+1) + E * powerTrace a E k

def strideSign (E : ℤ) (k : ℕ) : ℤ := -(-E)^k

variable {a k : ℕ} {E : ℤ}

theorem trace_formula (hA : Admissible a E) (k : ℕ) :
    (powerTrace a E k : ℝ) = alphaR a E ^ k + ((a : ℝ) - alphaR a E) ^ k := by
  have hα := alphaR_sq hA
  have hβ := alphaBar_sq hA
  induction k using Nat.twoStepInduction with
  | zero => norm_num [powerTrace]
  | one => simp [powerTrace]
  | more k h0 h1 =>
    rw [powerTrace,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,h0,h1,
      pow_add _ k 2,pow_add _ k 2,hα,hβ]
    ring

theorem product_roots (hA : Admissible a E) (k : ℕ) :
    alphaR a E ^ k * ((a : ℝ) - alphaR a E) ^ k = ((-E : ℤ) : ℝ)^k := by
  rw [← mul_pow]
  congr 1
  push_cast
  linear_combination -(alphaR_sq hA)

theorem conjugate_small (hA : Admissible a E) (hk : 1 ≤ k) :
    |((a : ℝ) - alphaR a E)^k| < 1 := by
  have hE : |(E : ℝ)| = 1 := by
    rcases E_cases hA with rfl | rfl <;> norm_num
  rw [alphaBar_eq hA,abs_pow,abs_mul,abs_neg,hE,one_mul,abs_of_pos (tU_pos hA)]
  exact pow_lt_one₀ (tU_pos hA).le (tU_lt_one hA) (by omega)

theorem trace_positive (hA : Admissible a E) (hk : 1 ≤ k) : 0 < powerTrace a E k := by
  have hu : 1 < alphaR a E ^ k := one_lt_pow₀ (one_lt_alphaR hA) (by omega)
  have hl := (abs_lt.mp (conjugate_small hA hk)).1
  have hp : (0:ℝ) < powerTrace a E k := by rw [trace_formula hA]; linarith
  exact_mod_cast hp

theorem stride_admissible (hA : Admissible a E) (hk : 1 ≤ k) :
    Admissible (powerTrace a E k).toNat (strideSign E k) := by
  have hp := trace_positive hA hk
  have he : strideSign E k = 1 ∨ strideSign E k = -1 := by
    have hs : (strideSign E k)^2 = 1 := by
      rw [strideSign,neg_sq,← pow_mul,Nat.mul_comm,pow_mul,neg_sq,E_sq hA,one_pow]
    exact sq_eq_one_iff.mp hs
  rcases he with h | h
  · exact Or.inl ⟨h,by omega⟩
  refine Or.inr ⟨h,?_⟩
  have hu : 1 < alphaR a E ^ k := one_lt_pow₀ (one_lt_alphaR hA) (by omega)
  have hn : (-E)^k = 1 := by unfold strideSign at h; omega
  have hr := product_roots hA k
  rw [← Int.cast_pow,hn,Int.cast_one] at hr
  have ht : (2:ℝ) < powerTrace a E k := by
    rw [trace_formula hA]
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ alphaR a E ^ k)
    nlinarith [sq_pos_of_ne_zero (by linarith : alphaR a E ^ k - 1 ≠ 0)]
  have hz : (2:ℤ) < powerTrace a E k := by exact_mod_cast ht
  omega

theorem stride_nonzero (hA : Admissible a E) (hk : 1 ≤ k) : Useq a E k ≠ 0 := by
  have hu : 1 < alphaR a E ^ k := one_lt_pow₀ (one_lt_alphaR hA) (by omega)
  have hl := (abs_lt.mp (conjugate_small hA hk)).2
  have hp : (0:ℝ) < Useq a E k := by
    rw [Useq_binet hA]
    exact div_pos (by linarith) (sD_pos hA)
  exact_mod_cast hp.ne'

theorem stride_formula (hA : Admissible a E) (hk : 1 ≤ k) (n : ℕ) :
    Useq a E (k*n) = Useq a E k * Useq (powerTrace a E k).toNat (strideSign E k) n := by
  let b := (powerTrace a E k).toNat
  let e := strideSign E k
  have hb : (b:ℝ) = alphaR a E ^ k + ((a:ℝ) - alphaR a E)^k := by
    rw [← trace_formula hA,← Int.cast_natCast,Int.toNat_of_nonneg (trace_positive hA hk).le]
  have he : (e:ℝ) = -(alphaR a E ^ k * ((a:ℝ) - alphaR a E)^k) := by
    rw [product_roots hA]
    simp [e,strideSign]
  have recU (j : ℕ) :
      Useq a E (k*(j+2)) = b * Useq a E (k*(j+1)) + e * Useq a E (k*j) := by
    apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,hb,he]
    simp only [Useq_binet hA,pow_mul]
    ring
  change _ = Useq a E k * Useq b e n
  induction n using Nat.twoStepInduction with
  | zero => simp [Useq]
  | one => simp [Useq]
  | more n h0 h1 =>
    have hstep : Useq b e (n+2) = b * Useq b e (n+1) + e * Useq b e n := by rw [Useq]
    rw [recU,h0,h1,hstep]
    ring

end LucasU
