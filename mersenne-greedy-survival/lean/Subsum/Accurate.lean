module
public import Subsum.Leak

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {D m N R H h q X : ℕ}

structure Accurate (D q X : ℕ) : Prop where
  total : |allCount q - E*q.totient| ≤ (6/(D:ℝ))*q.totient
  survivors : |passCount q X - q.totient| ≤ (6/(D:ℝ))*q.totient

theorem small_terms (g : Layout D m N R H h)
    (hlo : 2^D ≤ 2*q) (hhi : q ≤ 2^(2*D+2)) (hq : 0 < q) (hx : X ≤ N) :
    ((2:ℝ)^m*(2^(D/2)+1)) * D ≤ 2*q.totient ∧
    X*(1024*q*u (12*h)) * D ≤ (q.totient:ℝ) ∧ u m * D ≤ 1 := by
  have hd := g.lim₁
  have hh := g.bits
  have hm := g.lim₃
  have hp : 0 < (D:ℝ) := by positivity
  have hphi := phi_lower hq hhi hd
  have hb : (D:ℝ) ≤ 2^h := by exact_mod_cast g.depth.trans g.upper
  have hr := show (X:ℝ) ≤ 2^h by exact_mod_cast hx.trans g.upper
  have he : (2:ℝ)^m*2^(D/2)*D*D ≤ q := by
    calc
      _ ≤ (2:ℝ)^m*2^(D/2)*2^h*2^h := by gcongr
      _ ≤ (q:ℝ) := by
        apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
        rw [← pow_add,← pow_add,← pow_add,← pow_succ']
        exact (pow_le_pow_right₀ (by norm_num) (by omega : m+D/2+h+h+1 ≤ D)).trans
          (by exact_mod_cast hlo)
  have hi : (X:ℝ)*1024*D*D*u (12*h) ≤ 1 := by
    rw [u,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    refine le_trans (b:=(2:ℝ)^h*1024*2^h*2^h) (by gcongr) ?_
    rw [show (1024:ℝ) = 2^10 by norm_num,← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hu := up (12*h)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=D/2))
      (by positivity : 0 ≤ (2:ℝ)^m*D*D)
    linarith
  · apply le_of_mul_le_mul_right _ hp
    linarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) q)]
  · rw [u,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem accurate (g : Layout D m N R H h)
    (hlo : 2^D ≤ 2*q) (hhi : q ≤ 2^(2*D+2)) (hq : 2 ≤ q) (hx : X ≤ N)
    (hm : m ≤ X) (he : Leak q X m h) : Accurate D q X := by
  obtain ⟨h₁,h₂,h₃⟩ := small_terms g hlo hhi (by omega) hx
  have hd := g.lim₁
  have hp : 0 < (D:ℝ) := by positivity
  have hv := g.lim₃
  have hh := g.bits
  have ht : 0 ≤ (q.totient:ℝ) := by positivity
  constructor
  · rw [allCount,pool_eq hq,div_mul_eq_mul_div,le_div_iff₀ hp]
    have hb := grid_count (q:=q) (by omega) hhi hd le_rfl E_pos.le
    rw [sub_zero] at hb
    have hk : (2:ℝ)^(D/2) ≤ 2^m*(2^(D/2)+1) := by
      exact le_trans (le_add_of_nonneg_right zero_le_one)
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    exact (mul_le_mul_of_nonneg_right (hb.trans hk) hp.le).trans (h₁.trans (by linarith))
  · rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_right (total_slices (by omega) hhi hd (by omega) hm he) hp.le).trans ?_
    linarith [mul_le_mul_of_nonneg_right h₃ ht]

end Subsum
