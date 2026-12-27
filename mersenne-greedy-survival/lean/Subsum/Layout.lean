module
public import Subsum.Budget
public import Subsum.Run

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {D m N R H h W : ℕ} {C : ℝ}

structure Layout (D m N R H h : ℕ) : Prop where
  big : 4096 ≤ R
  pos : 1 ≤ H
  small : 120*h ≤ R
  low : H*R^10 ≤ m
  high : m*R^16 ≤ D
  room : R^42 ≤ D
  bits : 3 ≤ h
  depth : D ≤ N
  upper : N ≤ 2^h
  ctrl : ∃ C ≤ (R:ℝ), Control (rel m (120*h) N) C

namespace Layout
variable (g : Layout D m N R H h)
include g

theorem lim₁ : 2048 ≤ D :=
  (show 2048 ≤ R from le_trans (by decide) g.big).trans
    ((le_self_pow₀ (by have := g.big; omega : 1 ≤ R) (by decide : (42:ℕ) ≠ 0)).trans g.room)

theorem lim₂ : H*16 ≤ m ∧ R^10 ≤ m := by
  have h := g.big
  have hr : R ≤ R^10 := le_self_pow₀ (by omega) (by decide)
  exact ⟨(Nat.mul_le_mul_left H (by omega)).trans g.low,
    (Nat.le_mul_of_pos_left _ g.pos).trans g.low⟩

theorem lim₃ : 16*m ≤ D ∧ 120*h ≤ m := by
  have h := g.big
  have hr : R ≤ R^16 := le_self_pow₀ (by omega) (by decide)
  rw [mul_comm 16]
  exact ⟨(Nat.mul_le_mul_left m (by omega)).trans g.high,
    g.small.trans ((le_self_pow₀ (by omega) (by decide)).trans g.lim₂.2)⟩

theorem ready (hw : D ≤ W) : Ready W m (120*h) N (R^3) H h := by
  have hb := g.big
  have hh := g.bits
  have hp : 1 ≤ R := by omega
  have hx := g.lim₁
  have hy := g.lim₃
  have ht := g.small
  have hr : R^9*R ≤ m := (pow_succ R 9).symm.le.trans g.lim₂.2
  have h₁ : R ≤ R^8 := le_self_pow₀ hp (by decide)
  have h₂ : 6*R^8 ≤ R^9 := by rw [pow_succ R 8,mul_comm 6]; gcongr; omega
  have h₃ := (Nat.mul_le_mul_right R h₂).trans hr
  have h₄ : 6*R ≤ m := (Nat.mul_le_mul_right R
    (show 6 ≤ 6*R^8 by exact Nat.le_mul_of_pos_right _ (by positivity))).trans h₃
  obtain ⟨C,hc,ctrl⟩ := g.ctrl
  refine ⟨by omega,rfl,g.upper,by omega,by omega,
    packing (G:=R^8) (by omega) (by omega) (by omega) ?_ (by omega)
      g.upper (by positivity) ctrl ?_⟩
  · have he := Nat.mul_le_mul_left (R^8) ht
    have hi : R ≤ R^8*R := Nat.le_mul_of_pos_left _ (by positivity)
    rw [mul_assoc] at h₃
    omega
  · have hd := ((Nat.mul_le_mul_left m
      (Nat.pow_le_pow_right hp (by decide : (4:ℕ) ≤ 16))).trans g.high).trans hw
    unfold pricePack edgeLoss cutLoss
    push_cast
    exact budget (by exact_mod_cast hb) (by exact_mod_cast (show h ≤ R by omega))
      (by exact_mod_cast ht) hc (by positivity) (by positivity) ctrl.pos (by exact_mod_cast g.pos)
      (by exact_mod_cast g.low) (by exact_mod_cast hd) (by exact_mod_cast g.room.trans hw)

theorem run {r X : ℕ} {A : Finset ℕ} (hx : 2*X ≤ N) (hr : r ≤ m) (ha : A ∈ words r) :
    Run D X H r A := by
  have := g.lim₁
  have := g.lim₂.1
  have := g.lim₃
  exact finite_run (g.ready le_rfl) hx g.lim₁ g.bits (g.depth.trans g.upper)
    g.pos (by omega) (by omega) hr ha

end Layout

end Subsum
