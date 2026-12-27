module
public import Subsum.Shift

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m L N J H h X r : ℕ} {A : Finset ℕ}

theorem shift_saving (hh : 3 ≤ h) (hH : 1 ≤ H) (hd : D ≤ 2^h)
    (hx : X ≤ 2^h) (m : ℕ) :
    (6*2^H) * (X*(110*2^D*u m*u (12*h*H))) * (8*D:ℝ) < 2^D*u m := by
  have hi : H+2*h+13 ≤ 12*h*H := by nlinarith
  have hs : (5280:ℝ)*2^H*X*D < 2^(12*h*H) := by
    have hx' : (X:ℝ) ≤ 2^h := by exact_mod_cast hx
    have hd' : (D:ℝ) ≤ 2^h := by exact_mod_cast hd
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by positivity))
      hd' (by positivity) (by positivity)) ?_
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by norm_num) hi)
    rw [pow_add,pow_add,two_mul,pow_add]
    linarith [show 0 < (2:ℝ)^H*2^h*2^h by positivity]
  have hu : (5280:ℝ)*2^H*X*D*u (12*h*H) < 1 := by
    rw [u,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
    exact hs
  have ht := up m
  linarith [mul_lt_mul_of_pos_right hu (by positivity : 0 < (2:ℝ)^D*u m)]

def Run (D X H r : ℕ) (A : Finset ℕ) :=
  ∃ a : ℕ, 0 < a ∧ a < 2^(D+2) ∧ Odd a ∧ a.Coprime (2^(2*D)-1) ∧
    ∀ s : Bool, ∀ j : ℤ, |j| ≤ 2^H →
      Pass (shifted D s a j) X ∧ trace r (shifted D s a j) = A

theorem finite_run (hr : Ready D m L N J H h) (hx : 2*X ≤ N)
    (hd : 2048 ≤ D) (hh : 3 ≤ h) (hD : D ≤ 2^h) (hH : 1 ≤ H)
    (hs : H+5+m ≤ D) (hc : D/2+3+h+m ≤ D) (hr' : r ≤ m) (ha : A ∈ words r) :
    Run D X H r A := by
  have hy : A ∈ words m := words_mem.mpr fun _ ht =>
    mem_Icc.mpr ⟨(mem_Icc.mp (words_mem.mp ha ht)).1,
      (mem_Icc.mp (words_mem.mp ha ht)).2.trans hr'⟩
  have hp := amount_nn hy
  have hu := (add_le_add (le_refl (amount A)) (tail_ge m)).trans (amount_le hy)
  have he : (32:ℝ)*2^H ≤ 2^D*u m := by
    rw [u,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm (32:ℝ),
      show (32:ℝ) = 2^5 by norm_num,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hs
  have ht : (2:ℝ)^(D/2) * (8*D:ℝ) ≤ 2^D*u m := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show (D:ℝ) ≤ 2^h by exact_mod_cast hD) (by norm_num : (0:ℝ) ≤ 8)) (by positivity)) ?_
    rw [u,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
      show (8:ℝ) = 2^3 by norm_num,← mul_assoc,← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hc
  by_contra bad
  have no (a) (ha' : a ∈ centers D m (amount A)) :
      ∃ bj ∈ moves H, ¬ Pass (shifted D bj.1 a bj.2) X := by
    by_contra! hall
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := center_mem hr.large hp hu ha'
    refine bad ⟨a,h₁,h₂,h₃,h₄,fun s j hj => ⟨hall (s,j)
      (mem_product.mpr ⟨mem_univ _,mem_Icc.mpr (abs_le.mp hj)⟩),?_⟩⟩
    have hb := shifts_inside hr.large hp hu ha' s hj he
    exact early_prefix hr' ha hb.1 hb.2
  have hb := shift_bound hr hx hp hu he no (fun _ h₁ h₂ => (prefix_inside hy h₁ h₂).2)
  exact (shift_saving hh hH hD (show X ≤ 2^h by have := hr.size; omega) m).not_ge
    ((centers_bound hd hp ht).trans (mul_le_mul_of_nonneg_right hb (by positivity)))

end Subsum
