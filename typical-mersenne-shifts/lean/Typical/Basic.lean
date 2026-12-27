module
public import Mathlib

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology MeasureTheory

/-- Bit n selects the paper's term with index n + 1. -/
abbrev Bits := ℕ → Bool

def w (t : ℝ) (n : ℕ) := 1 / (2 ^ (n+1) - t)

def value (t : ℝ) (A : Bits) := ∑' n, if A n then w t n else 0

def endless (A : Bits) := ∀ k : ℕ, ∃ i ≥ k, A i = true

def u (m : ℕ) : ℝ := 1 / 2^m

def uniqueInfinite (t y : ℝ) :=
  ∃ A, endless A ∧ value t A = y ∧ ∀ B, value t B = y → B = A

def fieldAt (t : ℝ) := IntermediateField.adjoin ℚ ({t} : Set ℝ)

def success (t : ℝ) := ∀ x : ℝ, 0 < x → IsAlgebraic (fieldAt t) x →
  ∀ᶠ m in atTop, uniqueInfinite t (x * u m)

def avoids (t : ℝ) := ∀ A, endless A → Transcendental (fieldAt t) (value t A)

def avoidsField (t : ℝ) := ∀ A, endless A → value t A ∉ fieldAt t

def avoidsRat (t : ℝ) := ∀ A, endless A → ∀ q : ℚ, value t A ≠ q

def shifts := Set.Ioo (0:ℝ) 2

def miss (m : ℕ) := {t ∈ shifts | ¬ ∃ A, endless A ∧ value t A = u m}

def prob (s : Set ℝ) : ℝ := volume.real (s ∩ shifts) / 2

theorem up (m : ℕ) : 0 < u m := by unfold u; positivity
@[simp] theorem u_zero : u 0 = 1 := by simp [u]
theorem uadd (m n : ℕ) : u (m+n) = u m * u n := by simp [u,pow_add,mul_comm]
theorem step (m : ℕ) : u m = 2 * u (m+1) := by
  unfold u
  rw [pow_succ]
  field_simp
theorem anti : Antitone u :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
theorem u_le (m : ℕ) : u m ≤ 1 := by simpa using anti (Nat.zero_le m)
theorem u_half (m : ℕ) : u (m+1) ≤ 1/2 := by
  simpa [u] using anti (show 1 ≤ m+1 by omega)
theorem u_tends : Tendsto u atTop (𝓝 0) := by
  rw [show u = fun n : ℕ => ((1:ℝ)/2)^n by ext n; simp [u]]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem geom (n p : ℕ) (hp : 0 < p) :
    HasSum (fun j => u (n+1+j) ^ p) (u n ^ p / (2^p - 1)) := by
  have h := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ ((1:ℝ)/2)^p)
    (pow_lt_one₀ (by norm_num) (by norm_num) hp.ne')).mul_left (u (n+1) ^ p)
  have h2 := one_lt_pow₀ (by norm_num : (1:ℝ)<2) hp.ne'
  have e : u (n+1) ^ p * (1 - ((1:ℝ)/2)^p)⁻¹ = u n ^ p / (2^p - 1) := by
    rw [uadd, show u 1 = 1/2 by norm_num [u], mul_pow, div_pow, one_pow]
    field_simp
  rw [e] at h
  refine h.congr_fun fun j => ?_
  rw [uadd (n+1),mul_pow,pow_right_comm (1/(2:ℝ)) p j]
  simp [u]

theorem usum (n : ℕ) : HasSum (fun j => u (n+1+j)) (u n) := by
  simpa [show (2:ℝ)-1=1 by norm_num] using geom n 1 (by decide)

theorem wp {s : ℝ} (hs : s < 2) (n : ℕ) : 0 < w s n := by
  have h : (2:ℝ) ≤ 2^(n+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega)
  exact one_div_pos.mpr (sub_pos.mpr (hs.trans_le h))

theorem w_id {s : ℝ} (hs : s < 2) (n : ℕ) :
    w s n = u (n+1) + s * u (n+1) * w s n := by
  have h := one_div_pos.mp (wp hs n)
  unfold u w
  field_simp
  ring

theorem wu {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 2) (n : ℕ) : u (n+1) ≤ w s n := by
  linarith only [w_id hs.2 n,mul_nonneg (mul_nonneg hs.1 (up (n+1)).le) (wp hs.2 n).le]

theorem w_bound {s b : ℝ} (hs : s ∈ Set.Icc (0:ℝ) b) (hb : b < 2) (n : ℕ) :
    w s n ≤ (2 / (2 - b)) * u (n+1) := by
  have h := w_id (hs.2.trans_lt hb) n
  have l := mul_le_mul_of_nonneg_right
    (mul_le_mul hs.2 (u_half n) (up _).le (hs.1.trans hs.2)) (wp (hs.2.trans_lt hb) n).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

end Typical
