module

public import CoprimeSums.Mesh
public import CoprimeSums.Counting

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Tail

def scale (R j : ℕ) : ℝ := 5011*((j:ℝ)+1)^5 + 2^((j+1)/R)

theorem scale_pos (R j : ℕ) : 0 ≤ scale R j := by unfold scale; positivity

theorem tame {x : ℝ} (h : 0 < x) (hh : x < 1) :
    ∃ R : ℕ, 0 < R ∧ Summable fun j : ℕ => scale R j * x^j := by
  obtain ⟨y,hy,h1⟩ := exists_between hh
  have hy0 := h.trans hy
  let a := x/y
  have ha : 0 < a := div_pos h hy0
  have ha' : a < 1 := (div_lt_one hy0).mpr hy
  obtain ⟨R,hr⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) ha'
  have hp : 0 < R := Nat.pos_of_ne_zero (by intro he; rw [he,pow_zero] at hr; linarith)
  refine ⟨R,hp,?_⟩
  have cost (j : ℕ) : 2^((j+1)/R)*x^j ≤ 2*y^j := by
    have hj : (j+1)/R ≤ j/R+1 := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
      have := Nat.lt_mul_div_succ j hp
      rw [mul_comm R] at this
      omega
    have hd : (2:ℝ)^(j/R) * a^j ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha'.le (Nat.div_mul_le_self j R))
        (by positivity : (0:ℝ) ≤ 2^(j/R))).trans ?_
      rw [mul_comm (j/R) R,pow_mul,←mul_pow]
      exact pow_le_one₀ (by positivity) (by linarith)
    calc
      _ ≤ 2^(j/R+1) * x^j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ = 2*y^j * (2^(j/R) * a^j) := by
        rw [pow_succ,show a=x/y from rfl,div_pow]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hd
  have hs : Summable fun j : ℕ => ((j:ℝ)+1)^5 * x^j := by
    have hv := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 5 (r := x) (by rwa [Real.norm_of_nonneg h.le]))
    apply (hv.mul_right x⁻¹).congr
    intro n
    simp only [Nat.cast_add,Nat.cast_one,pow_succ x]
    field_simp
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (scale_pos R j) (pow_nonneg h.le _)) _
    ((hs.mul_left 5011).add ((summable_geometric_of_lt_one hy0.le h1).mul_left 2))
  intro j
  dsimp [scale]
  linarith only [cost j]

end Tail
end CoprimeSums
