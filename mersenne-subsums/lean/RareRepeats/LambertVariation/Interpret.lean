module

public import RareRepeats.LambertVariation.Decode

@[expose] public section
noncomputable section
namespace LambertVariation.Sequence
open Finset Real
open scoped Classical

variable {f : ℕ → ℤ} {b m d : ℕ} (A : Sequence b f)

theorem small_pulse {k : ℕ}
    (hs : (2:ℝ) < (b:ℝ)^d) (hl : (A.L:ℝ) ≤ (b:ℝ)^d)
    (hc : (contribution f (m+(8*d+1)):ℝ) ≤ (b:ℝ)^k)
    (ht : reading b f (m+(8*d+1)) ≤ (b:ℝ)^k) :
    A.pulse m (8*d) < (b:ℤ)^(k+d*2) := by
  have hn := A.hb
  have hh : (A.pulse m (8*d):ℝ) < (b:ℝ)^(k+d*2) := by
    rw [A.pulse_cast,pow_add,pow_mul _ d 2]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hc ht)
      (Nat.cast_nonneg _)) ?_
    have hu : (2:ℝ)*A.L < ((b:ℝ)^d)^2 := by nlinarith
    linarith only [mul_lt_mul_of_pos_left hu (by positivity : 0 < (b:ℝ)^k)]
  exact_mod_cast hh

theorem detectable {bit : Prop}
    (hs : (2:ℝ) < (b:ℝ)^d) (hl : (A.L:ℝ) ≤ (b:ℝ)^d)
    (off : ¬bit → (contribution f (m+(8*d+1)):ℝ) ≤ (b:ℝ)^(2*d))
    (on : bit → (b:ℤ)^(4*d) ≤ contribution f (m+(8*d+1)) ∧
      contribution f (m+(8*d+1)) < (b:ℤ)^(6*d))
    (tail : reading b f (m+(8*d+1)) ≤ (b:ℝ)^(2*d)) :
    A.pulse m (8*d) < (b:ℤ)^(8*d+1) ∧
    (bit ↔ (b:ℤ)^(4*d) ≤ A.pulse m (8*d)) := by
  have hn := A.hb
  have hb : (1:ℤ) ≤ b := by omega
  by_cases he : bit
  · obtain ⟨h1,h2⟩ := on he
    have h3 : (1:ℝ) ≤ b := by exact_mod_cast hb
    have hh := A.small_pulse hs hl (m:=m) (k:=6*d) (by exact_mod_cast h2.le)
      (tail.trans (pow_le_pow_right₀ h3 (by omega)))
    refine ⟨hh.trans_le (pow_le_pow_right₀ hb (by omega)),iff_of_true he ?_⟩
    refine h1.trans ?_
    have h4 : (1:ℝ) ≤ A.L := by exact_mod_cast A.pos
    have h5 : (contribution f (m+(8*d+1)):ℝ) ≤ A.pulse m (8*d) := by
      rw [A.pulse_cast]
      exact le_trans (le_mul_of_one_le_left (by exact_mod_cast A.count_nn _) h4)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (A.read_nn _)) (by positivity))
    exact_mod_cast h5
  · have hh := A.small_pulse hs hl (off he) tail
    rw [show 2*d+d*2=4*d by omega] at hh
    exact ⟨hh.trans_le (pow_le_pow_right₀ hb (by omega)),iff_of_false he hh.not_ge⟩

end LambertVariation.Sequence
