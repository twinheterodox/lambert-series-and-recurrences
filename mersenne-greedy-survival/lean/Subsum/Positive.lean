module
public import Subsum.Expansion

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {x : ℝ} {m n y r : ℕ} {A : Finset ℕ}

def Stream (A : Finset ℕ) (y j : ℕ) : ℝ :=
  (#(hits A (y+(j+1))):ℝ) * u (j+1)

/-- Keeping the contribution at the failed step alone covers the excess. -/
theorem positive (h : Near x m n A) (hy : n ≤ y) (ht : y < 2*n)
    (hr : HasSum (Stream A y) (2^y * amount A - r)) : (r:ℝ) < 2^y*x := by
  have hn := (h.limits _ h.last).1
  have hp : 0 < n := by omega
  have he : ∑ l ∈ range y, (if n ∣ l+1 then u (l+1) else 0) = u n := by
    rw [sum_eq_single_of_mem (n-1) (mem_range.mpr (by omega))]
    · rw [Nat.sub_add_cancel hp,ite_eq_left (dvd_refl _)]
    intro l hl hn'
    apply ite_eq_right
    have := mem_range.mp hl
    rintro ⟨_|_|b,hb⟩
    · simp at hb
    · simp at hb; omega
    · rw [Nat.mul_succ,Nat.mul_succ] at hb
      omega
  have hb := ((hasSum_nat_add_iff' y).mpr (one_w hp))
  rw [he] at hb
  have hs := hb.mul_left ((2:ℝ)^y)
  have bound : (2:ℝ)^y * (w n - u n) ≤ 2^y * amount A - r := by
    refine hasSum_le ?_ hs hr
    intro b
    simp only [Stream,show b+y+1=y+(b+1) by omega]
    split
    · rename_i hd
      have hc : 1 ≤ #(hits A (y+(b+1))) :=
        card_pos.mpr ⟨n,mem_filter.mpr ⟨h.last,hd⟩⟩
      refine le_trans ?_ (le_mul_of_one_le_left (up (b+1)).le (by exact_mod_cast hc))
      rw [uadd y,show u y = 1/2^y from rfl]
      field_simp
      exact le_rfl
    · rw [mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (up _).le
  linarith [mul_lt_mul_of_pos_left h.close (by positivity : (0:ℝ) < 2^y)]

/-- An upper bound strictly below one rules out an integral reading. -/
def Guard (y : ℕ) : Prop :=
  ∀ (A : Finset ℕ), (∀ d ∈ A, 32 < d ∧ d ≤ y) →
  ∀ R, HasSum (Stream A y) R → R < 1

theorem excludes (h : Near x 32 n A) (hy : n ≤ y) (ht : y < 2*n)
    (hg : Guard y) (hi : ∃ z : ℕ, (2:ℝ)^y * x = z) : False := by
  obtain ⟨r,hr⟩ := read_sum (A:=A) (fun d hd => lt_trans (by decide) (h.limits d hd).1) y
  obtain ⟨z,hz⟩ := hi
  have hp := positive h hy ht hr
  rw [hz] at hp
  have hu := hg A (fun d hd => ⟨(h.limits d hd).1,(h.limits d hd).2.trans hy⟩) _ hr
  have hrz : r+1 ≤ z := by exact_mod_cast hp
  have hrz' : (r:ℝ)+1 ≤ z := by exact_mod_cast hrz
  linarith [mul_le_mul_of_nonneg_left h.above (by positivity : (0:ℝ) ≤ 2^y)]

end Subsum
