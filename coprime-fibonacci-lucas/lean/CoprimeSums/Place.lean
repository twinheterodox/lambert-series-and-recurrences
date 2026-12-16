module

public import CoprimeSums.Tails

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
open Tail
variable {w : World} {q R d N : ℕ} {tag : ℕ → ℕ}
    {ι F : Type} [Field F] {color : ℕ → ι} {f : ι → ℕ → F}
    {σ : F →+* ℂ} {x B : ℝ}

theorem measured (hs : w.Scheduled tag N)
    (ht : w.spaced (avoidFactor q) (margin q) R tag) (hr : 0 < R) (hh : R ≤ w.H)
    (hd : d ∈ w.rows q) (hb : 0 ≤ B) (hx : 0 < x)
    (hf : ∀ n k, ‖σ (f (color n) (k % q))‖ ≤ B) (u v : Bool) (j : ℕ) :
    ‖σ (digit w.S q color f (w.point N (d,u,v) j))‖ * x^j ≤
      B*(w.H:ℝ)^3 * (scale R j*x^j) := by
  let k := w.point N (d,u,v) j
  obtain ⟨h1,h2⟩ := mem_filter.mp hd
  have he := local_count hs ht (by unfold margin; omega) hr hh
    ((w.mem_labels (i := (d,u,v))).mpr (mem_Icc.mp h1)) h2 j
  have hle : (#(divs w.S k) : ℝ) ≤ 5011*(w.H:ℝ)^3*((j:ℝ)+1)^5 + 2^((j+1)/R) := by
    exact_mod_cast he
  have hw : (1:ℝ) ≤ w.H := by exact_mod_cast w.hh
  have hm : (#(divs w.S k) : ℝ) ≤ (w.H:ℝ)^3*scale R j := by
    unfold scale
    have hh' := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) hw)
      (show 0 ≤ (2:ℝ)^((j+1)/R) by positivity)
    linarith only [hle,hh']
  rw [←mul_assoc, mul_assoc B]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hb)
  unfold digit
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ divs w.S k, B := sum_le_sum fun n _ => hf n k
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem endpoints (hs : w.Scheduled tag N)
    (ht : w.spaced (avoidFactor q) (margin q) R tag) (hr : 0 < R) (hh : R ≤ w.H)
    (hd : d ∈ w.rows q) (hb : 0 ≤ B) (hx : 0 < x) (hx1 : x < 1)
    (hf : ∀ n k, ‖σ (f (color n) (k % q))‖ ≤ B)
    {α : F} {T : ℕ → F} (hα : α ≠ 0) (hy : ‖σ (T 0)‖ ≤ B)
    (htail : Recur α (digit w.S q color f) T)
    (hg : Summable fun j : ℕ => scale R j * x^j)
    (he : (Series σ α (digit w.S q color f) (T 0) ∧ ‖(σ α)⁻¹‖ ≤ x) ∨ ‖σ α‖ ≤ x)
    (u : Bool) :
    ‖σ (T (N/d+w.shift (d,u,false)))‖ ≤
      (B + B * (∑' j, scale R j*x^j)) * (w.H:ℝ)^3 := by
  let g (j : ℕ) := B*(w.H:ℝ)^3*(scale R j*x^j)
  have hw : (1:ℝ) ≤ w.H := by exact_mod_cast w.hh
  have hn (j : ℕ) : 0 ≤ g j :=
    mul_nonneg (by positivity) (mul_nonneg (scale_pos R j) (by positivity))
  have hsum : Summable g := hg.mul_left _
  have h0 : digit w.S q color f 0 = 0 := by simp [digit, divs]
  have hv := measured hs ht hr hh hd hb hx hf u
  calc
    _ ≤ ‖σ (T 0)‖ + ∑' j, g j := by
      rcases he with he|he
      · refine le_add_of_nonneg_of_le (norm_nonneg _) (forward htail ((map_ne_zero σ).mpr hα) h0
          he.1 he.2 hsum hn (hv true))
      · exact backward htail he hx1.le hsum hn (hv false)
    _ ≤ _ := by
      unfold g
      rw [hg.tsum_mul_left]
      linarith only [hy,le_mul_of_one_le_right hb (one_le_pow₀ (n := 3) hw)]

end World
end CoprimeSums
