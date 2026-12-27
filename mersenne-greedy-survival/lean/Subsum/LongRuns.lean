module
public import Subsum.Choices

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter
variable {D X H h k : ℕ} {B α β x : ℝ}

theorem depth_le (hB : 0 ≤ B) (hk : B ≤ k) (hx : 0 ≤ x) (hD : x ≤ (D:ℝ)+1) :
    depth B x ≤ (D+1)^k := by
  refine Nat.floor_le_of_le ?_
  push_cast
  refine (Real.rpow_le_rpow hx hD hB).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) hk

theorem pick_band (ha : α < 1) : ∃ K : ℕ, 64 ≤ K ∧ K*α ≤ (K:ℝ)-32 := by
  obtain ⟨n,hn⟩ := exists_nat_ge (32/(1-α))
  refine ⟨n+64,by omega,?_⟩
  have hh := (div_le_iff₀ (by linarith : 0 < 1-α)).mp hn
  push_cast
  linarith

theorem Run.shrink {r : ℕ} {A : Finset ℕ} (g : Run D X H r A) (hh : h ≤ H) :
    Run D X h r A := by
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅⟩ := g
  exact ⟨a,h₁,h₂,h₃,h₄,fun s j hj => h₅ s j
    (hj.trans (pow_le_pow_right₀ (by norm_num) hh))⟩

theorem common_runs (hB : 1 < B) (hb : 0 < β) (ha : β < α) (hu : α < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ r ≤ ⌊(D:ℝ)^α⌋₊, ∀ A ∈ words r,
      Run D (depth B D) (width D β) r A := by
  obtain ⟨K,hK,hK'⟩ := pick_band hu
  obtain ⟨k,hk⟩ := exists_nat_ge B
  filter_upwards [choices hK (hb.trans ha).le hK' k,eventually_ge_atTop 1] with D hg hd r hr A hA
  have ht := depth_le (by linarith : 0 ≤ B) hk (Nat.cast_nonneg D)
    (by linarith : (D:ℝ) ≤ (D:ℝ)+1)
  have he : r ≤ width D α := hr.trans (Nat.floor_le_ceil _)
  have hh : width D β ≤ width D α := Nat.ceil_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) ha.le)
  exact (hg.1.run ((Nat.mul_le_mul_left _ ht).trans hg.2)
    (he.trans ((Nat.le_mul_of_pos_right _ (by decide : 0 < 16)).trans hg.1.lim₂.1)) hA).shrink hh

end Subsum
