module
public import Subsum.Fresh

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {m v s j : ℕ}

def diffWeight (n : ℕ) : ℝ := 1/(n+1:ℝ) - 1/(n+2:ℝ)

theorem weight_nn (n : ℕ) : 0 ≤ diffWeight n :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem weight_sum (S : Finset ℕ) : ∑ i ∈ S, diffWeight i ≤ 1 := by
  let N := S.sup id + 1
  have h : S ⊆ range N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  refine le_trans (sum_le_sum_of_subset_of_nonneg h fun i _ _ => weight_nn i) ?_
  have he : ∑ i ∈ range N, diffWeight i = 1 - 1/(N+1:ℝ) := by
    simpa [diffWeight,add_assoc,show (1:ℝ)+1=2 by norm_num] using
      sum_range_sub' (fun i : ℕ => 1/(i+1:ℝ)) N
  rw [he]
  exact sub_le_self _ (by positivity)

theorem child_weight (hm : 5*j ≤ m) :
    (∑ i ∈ kids m v j, (i:ℝ)^18) ≤ (v:ℝ)^18/512 := by
  let A := kids m v j
  have ha (i) (hi : i ∈ A) : ∃ d : ℕ, 2 ≤ d ∧ i*d = v+j := (child hi).2.2
  choose! d hd he using ha
  let t i := d i - 2
  have hin : Set.InjOn t A := by
    intro i hi k hk h
    have h₁ := hd i hi
    have h₂ := hd k hk
    unfold t at h
    have hdi : d i = d k := by omega
    exact mul_right_cancel₀ (by omega : d i ≠ 0)
      ((he i hi).trans (by rw [hdi,he k hk]))
  have hb (i) (hi : i ∈ A) :
      (i:ℝ)^18 ≤ (v:ℝ)^18/512 * diffWeight (t i) := by
    have h₁ := hd i hi
    have h₂ := he i hi
    have h₃ := (child hi).2.1
    have h₀ := (child hi).1
    have h₄ := Nat.mul_le_mul_left i h₁
    have hip : (i:ℝ) ≤ (3/5)*v := by
      have he' : 5*(i:ℝ) ≤ 3*v := by exact_mod_cast (show 5*i ≤ 3*v by omega)
      linarith
    have hx := pow_le_pow_left₀ (by positivity) hip 16
    rw [mul_pow] at hx
    have ht : (t i:ℝ) + 2 = d i := by
      exact_mod_cast (show t i + 2 = d i by unfold t; omega)
    have hi2 : (i:ℝ)^2 ≤ 4*v^2 * diffWeight (t i) := by
      have hs : (i:ℝ)*d i ≤ 2*v := by exact_mod_cast (show i*d i ≤ 2*v by omega)
      rw [← ht] at hs
      have hs' := pow_le_pow_left₀ (by positivity) hs 2
      unfold diffWeight
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (i:ℝ)^2 by positivity)
        (show 0 ≤ (t i:ℝ)+2 by positivity)]
    have ht' := mul_le_mul hx hi2 (by positivity) (by positivity)
    calc
      _ = (i:ℝ)^16 * i^2 := by ring
      _ ≤ _ := ht'
      _ ≤ _ := by
        have hw := mul_nonneg (show 0 ≤ (v:ℝ)^18 by positivity) (weight_nn (t i))
        linarith
  calc
    _ ≤ _ := sum_le_sum hb
    _ = (v:ℝ)^18/512 * ∑ i ∈ A.image t, diffWeight i := by rw [← mul_sum,sum_image hin]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (weight_sum _)

end Subsum
