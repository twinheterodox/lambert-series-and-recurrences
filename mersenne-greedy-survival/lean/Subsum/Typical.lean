module
public import Subsum.Exceptional
public import Subsum.Repeating

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter Topology
open scoped Classical
variable {B : ℝ} {k Q q D : ℕ}
def saving (Q : ℕ) := 2^level 64 (level 2 Q)

theorem saving_top : Tendsto saving atTop atTop := by
  have h := (level_top (by decide : 0 < 64)).comp (level_top (by decide : 0 < 2))
  exact tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) h

theorem step_range (hB : 1 < B) (hk : B ≤ k) (hd : 1 ≤ D)
    (lo : 2^D ≤ q) (hi : q ≤ 2^(2*D+2)) :
    D ≤ steps B q ∧ steps B q ≤ (D+1)^(2*k) := by
  have hl : (D:ℝ) ≤ Real.logb 2 q := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
      (by exact_mod_cast lo : (2:ℝ)^D ≤ q)
    simpa [Real.logb_pow] using he
  have ht : Real.logb 2 q ≤ ↑(2*D+2:ℕ) := by
    have hq : 0 < q := (by positivity : 0 < 2^D).trans_le lo
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
      (by exact_mod_cast hi : (q:ℝ) ≤ 2^(2*D+2))
    simpa [Real.logb_pow] using he
  have hp : (1:ℝ) ≤ D := by exact_mod_cast hd
  constructor
  · exact Nat.le_floor (hl.trans (Real.self_le_rpow_of_one_le (hp.trans hl) hB.le))
  · refine Nat.floor_le_of_le ?_
    rw [pow_mul]
    push_cast
    have h : Real.logb 2 q ≤ ((D:ℝ)+1)^2 := by push_cast at ht; nlinarith
    refine (Real.rpow_le_rpow (by linarith) h (by linarith : 0 ≤ B)).trans ?_
    rw [← Real.rpow_natCast _ k]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) hk

theorem typical (hB : 1 < B) :
    ∀ᶠ Q : ℕ in atTop, ∃ U : Finset ℕ, saving Q * #U ≤ 6*Q ∧
      ∀ q ∈ Icc 1 Q, q ∉ U → 0 < level 2 q ∧
        Accurate (level 2 Q) q (steps B q) ∧ Accurate (level 2 Q) q (steps B Q) := by
  obtain ⟨k,hk⟩ := exists_nat_ge B
  have hc := choices (by decide : 64 ≤ 64) (le_refl (0:ℝ)) (by norm_num) (2*k)
  filter_upwards [eventually_ge_atTop 1,(level_top (by decide : 0 < 2)).eventually hc]
    with Q hQ hg
  let D := level 2 Q
  obtain ⟨hd,hu⟩ := band_range (by decide : 0 < 2) hQ (show level 2 Q = D from rfl)
  have hQ' : Q ≤ 2^(2*D+2) := by rw [mul_add,mul_one] at hu; exact hu.le
  obtain ⟨g,h₀⟩ := hg
  have hw (D : ℕ) : width D 0 = 1 := by simp [width]
  rw [hw] at g
  have hb : 2048 ≤ D := g.lim₁
  have hm := g.lim₃
  refine ⟨_,fault_cost g hd,fun q hv hn => ?_⟩
  have ht := not_or.mp fun h => hn (mem_filter.mpr ⟨hv,h⟩)
  have hq : 2^D ≤ q := le_of_not_gt ht.1
  have hs := (mem_Icc.mp hv).2
  have hp := Nat.le_log_of_pow_le (by decide : 1 < 2) hq
  have hh : 2 ≤ q := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ D by omega)) hq
  have hx {a} (hl : 2^D ≤ a) (hu : a ≤ Q) : Accurate D q (steps B a) := by
    obtain ⟨h₁,h₂⟩ := step_range hB hk (by omega : 1 ≤ D) hl (hu.trans hQ')
    have he := (Nat.mul_le_mul_left 2 h₂).trans h₀
    exact accurate g (by omega) (hs.trans hQ') hh (by omega) (by omega)
      (clean_leak g he (by omega) (not_not.mp ht.2))
  exact ⟨by unfold level; omega,hx hq hs,hx (hq.trans hs) le_rfl⟩

end Subsum
