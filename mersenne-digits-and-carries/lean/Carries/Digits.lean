module
public import Carries.Definitions
public import Carries.Basic

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

theorem grid_step {a b t : ℝ} (h : a < b) (ha : ∃ z : ℤ, t*a = z)
    (hb : ∃ z : ℤ, t*b = z) (ht : 0 < t) : t*a+1 ≤ t*b := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨w,hw⟩ := hb
  have he := mul_lt_mul_of_pos_left h ht
  rw [hz,hw] at he ⊢
  exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_lt.mp he)

theorem grid (r : ℚ) (m : ℕ) :
    ∃ z : ℤ, (2*r.den:ℝ) * Int.fract ((2:ℝ)^m*r) = z := by
  refine ⟨2 * (2:ℤ)^m * r.num - 2*r.den*⌊(2:ℝ)^m*r⌋,?_⟩
  rw [Int.fract, mul_sub]
  push_cast
  congr 1
  rw [Rat.cast_def]
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  field_simp

theorem match_of_err (r : ℚ) (y : ℝ) (m : ℕ)
    (h : (2*r.den:ℝ) * err y r m < 1) :
    bit y m = bit r m := by
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have ht : (0:ℝ) < 2 * r.den := by positivity
  have hs := grid_step (Int.fract_lt_one ((2:ℝ)^m*r)) (grid r m)
    ⟨2*r.den, by simp⟩ ht
  have he : Int.fract ((2:ℝ)^m*y) = Int.fract ((2:ℝ)^m*r) + err y r m := by
    have hsum : Int.fract ((2:ℝ)^m*r) + err y r m < 1 := by
      apply lt_of_mul_lt_mul_left _ ht.le
      linarith
    rw [← Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _)
      (Int.fract_nonneg _), hsum⟩, err, Int.fract_add_fract, add_comm (Int.fract _),
      Int.fract_add_fract]
    congr 1
    ring
  have hn : 0 ≤ err y r m := Int.fract_nonneg _
  unfold bit
  rw [he]
  apply propext
  constructor
  · intro hy
    by_contra! hr
    have hh := grid_step hr (grid r m) ⟨r.den, by push_cast; ring⟩ ht
    linarith [mul_le_mul_of_nonneg_left hy ht.le]
  · intro hr
    linarith

theorem digit_agreement (r : ℚ) (y : ℝ)
    (h : Tendsto (fun X => mean X (err y r)) atTop (𝓝 0)) : Matches y r := by
  have hl := h.const_mul (2 * (r.den:ℝ))
  rw [mul_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
  · intro X
    simp only [freq,mean]
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  intro X
  simp only [freq,mean, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro m _
  split
  · rename_i hne
    exact le_of_not_gt (fun hlt => hne (match_of_err r y m hlt))
  exact mul_nonneg (by positivity) (Int.fract_nonneg _)

end Carries
