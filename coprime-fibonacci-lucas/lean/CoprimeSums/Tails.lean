module

public import CoprimeSums.Decay

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Tail

variable {F : Type} [Field F] {α : F} {b T : ℕ → F} {σ : F →+* ℂ}
    {x : ℝ} {n : ℕ} {g : ℕ → ℝ}

def Series (σ : F →+* ℂ) (α : F) (b : ℕ → F) (y : F) :=
  HasSum (fun k : ℕ => σ (b k)*(σ α)⁻¹^k) (σ y)

theorem ahead (hr : Recur α b T) (ha : σ α ≠ 0) (hb : b 0 = 0)
    (hs : Series σ α b (T 0)) (n : ℕ) :
    HasSum (fun k : ℕ => σ (b (n+k))*(σ α)⁻¹^k) (σ (T n) + σ (b n)) := by
  induction n with
  | zero => simpa [hb] using (show HasSum _ _ from hs)
  | succ n ih =>
    have hv := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (σ α)
    simp only [sum_range_one,add_zero,pow_zero,mul_one,add_sub_cancel_right] at hv
    rw [hr,map_sub,map_mul,sub_add_cancel]
    refine hv.congr_fun fun k => ?_
    rw [show n+(k+1) = n+1+k by omega,pow_succ]
    field_simp

theorem forward (hr : Recur α b T) (ha : σ α ≠ 0) (hb : b 0 = 0)
    (hs : Series σ α b (T 0)) (hx : ‖(σ α)⁻¹‖ ≤ x)
    (hg : Summable g) (hn : ∀ j, 0 ≤ g j)
    (hd : ∀ j, ‖σ (b (n+j))‖ * x^j ≤ g j) :
    ‖σ (T n)‖ ≤ ∑' j, g j := by
  have hv := (hasSum_nat_add_iff' 1).mpr (ahead hr ha hb hs n)
  simp only [sum_range_one,add_zero,pow_zero,mul_one,add_sub_cancel_right] at hv
  have hg' := (summable_nat_add_iff 1).mpr hg
  refine (hv.norm_le_of_bounded hg'.hasSum ?_).trans ?_
  · intro j
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)).trans (hd _)
  · rw [← hg.sum_add_tsum_nat_add 1,sum_range_one]
    exact le_add_of_nonneg_left (hn _)

theorem backward (hr : Recur α b T) (hx : ‖σ α‖ ≤ x) (hx' : x ≤ 1)
    (hg : Summable g) (hn : ∀ j, 0 ≤ g j)
    (hd : ∀ j, ‖σ (b (n-j))‖ * x^j ≤ g j) :
    ‖σ (T n)‖ ≤ ‖σ (T 0)‖ + ∑' j, g j := by
  have he (m : ℕ) : α^m*T 0 - T m = ∑ j ∈ range m, b (m-j)*α^j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ',show (∑ j ∈ range m, b (m.succ-(j+1))*α^(j+1)) =
          α * ∑ j ∈ range m, b (m-j)*α^j by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.succ_sub_succ_eq_sub,pow_succ]; ring,← ih,hr,pow_succ]
      simp only [Nat.sub_zero,pow_zero,mul_one]
      ring
  have hh := congrArg σ (he n)
  rw [map_sub,map_mul,map_pow,map_sum] at hh
  rw [show σ (T n) = (σ α)^n * σ (T 0) - ∑ j ∈ range n, σ (b (n-j)*α^j) by rw [←hh,sub_sub_cancel]]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx.trans hx'))
  · refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (hg.sum_le_tsum (range n) fun i _ => hn i))
    intro j _
    rw [map_mul,map_pow,norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (norm_nonneg _)).trans (hd _)

end Tail
end CoprimeSums
