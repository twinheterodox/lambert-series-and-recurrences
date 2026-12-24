module

public import RareRepeats.LambertVariation.CombineWheel

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

variable {a N H K j p : ℕ}

def width (a N K H : ℕ) := 2*N*H + ceiling a K H + a + H

def wheel (a N K H : ℕ) := Nat.factorial (width a N K H)

theorem wheel_pos (a N K H : ℕ) : 0 < wheel a N K H := Nat.factorial_pos _

theorem small (hp : Nat.Prime p) (h : p ≤ 2*N*H) : p ∣ wheel a N K H :=
  Nat.dvd_factorial hp.pos (by unfold width;omega)

structure Hub (a N K H : ℕ) where
  r : ℕ
  ha : 0 < a
  atK : (r+K).gcd ((wheel a N K H)^2) = a
  bound : ∀ j, (r+j).gcd ((wheel a N K H)^2) ≤ ceiling a K j

theorem hub (ha : 0 < a) (N K H : ℕ) : Nonempty (Hub a N K H) := by
  let W := (wheel a N K H)^2
  have hw : 0 < W := pow_pos (wheel_pos _ _ _ _) _
  have hu : (a+1).Coprime (a+2) := by
    rw [show a+2=a+1+1 by rfl,add_comm (a+1) 1,Nat.coprime_add_self_right]
    simp
  obtain ⟨x,hx⟩ := make_root hu W hw
  obtain ⟨r,hr⟩ := offset W K (a*x) hw
  have h1 : a ∣ W := dvd_trans (Nat.dvd_factorial ha
    (show a ≤ width a N K H by unfold width;omega)) (dvd_pow_self _ (by decide : 2 ≠ 0))
  exact ⟨⟨r,ha,hr.gcd_eq.trans ((hx.1.gcd_mul_right_cancel a).trans
    (Nat.gcd_eq_left h1)),fun _ => size ha hr hx⟩⟩

namespace Hub
variable (C : Hub a N K H)

def h (j : ℕ) := (C.r+j).gcd ((wheel a N K H)^2)

theorem pos (j : ℕ) : 0 < C.h j :=
  Nat.gcd_pos_of_pos_right _ (pow_pos (wheel_pos _ _ _ _) _)

theorem divides (hj : j ≤ H) : C.h j ∣ wheel a N K H := by
  apply Nat.dvd_factorial (C.pos j)
  have h : ceiling a K j ≤ ceiling a K H := by unfold ceiling;gcongr
  exact (C.bound j).trans (h.trans (by unfold width;omega))

theorem late (hj : K ≤ j) : C.h j ≤ 4*factor a*(j+1)^2 := by
  refine (C.bound j).trans ?_
  unfold ceiling
  rw [mul_comm 4, mul_assoc,show 4=2^2 by decide,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem projection {α z s u : ℕ} (hc : α.Coprime (wheel a N K H))
    (hz : z ≡ α*C.r [MOD (wheel a N K H)^2])
    (hs : s ≡ α*j [MOD (wheel a N K H)^2])
    (hy : u ≡ z [MOD (wheel a N K H)^2]) :
    (u+s).gcd ((wheel a N K H)^2) = C.h j := by
  have he := ((hy.trans hz).add hs).gcd_eq
  rw [← mul_add] at he
  exact he.trans ((hc.pow_right 2).gcd_mul_left_cancel _)

end Hub
end LambertVariation.Congruence
