module

public import RareRepeats.LambertVariation.SmallPart

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

variable {a x W r K j p u y g : ℕ}

theorem form_bounds (ha : 0 < a) (hl : a < u) (hu : u ≤ a+2) :
    0 < (form a u K j).natAbs ∧
      (form a u K j).natAbs ≤ (2*a+2)*(K+j+1) := by
  have h1 : (u:ℤ)*(j:ℤ) ≤ (2*a+2)*(j:ℤ) := by gcongr;omega
  have h2 : (u:ℤ)*(K:ℤ) ≤ (2*a+2)*(K:ℤ) := by gcongr;omega
  have h3 := Int.mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg j)
  have h4 := Int.mul_nonneg (Int.natCast_nonneg u) (Int.natCast_nonneg K)
  constructor
  · rw [Int.natAbs_pos]
    unfold form
    rcases le_or_gt K j with h|h
    · have := Int.mul_nonneg (Int.natCast_nonneg u)
        (show 0 ≤ (j:ℤ)-K by omega)
      omega
    · have hh : (u:ℤ)*((j:ℤ)-K) ≤ (u:ℤ)*(-1) := by gcongr;omega
      omega
  · have hh : (form a u K j).natAbs ≤ (2*a+2)*(K+j+1) := by
      suffices (↑(form a u K j).natAbs:ℤ) ≤ ↑((2*a+2)*(K+j+1):ℕ) by exact_mod_cast this
      rw [Int.natCast_natAbs,abs_le]
      unfold form
      push_cast
      constructor <;> linarith
    exact hh

def factor (a : ℕ) := (2*a+2)^2

def ceiling (a K H : ℕ) := factor a*(K+H+1)^2

theorem size (ha : 0 < a) (hr : r+K ≡ a*x [MOD W]) (hx : Root (a+1) (a+2) W x) :
    (r+j).gcd W ≤ ceiling a K j := by
  have h1 := form_bounds (K:=K) (j:=j) ha (by omega : a < a+1) (by omega)
  have h2 := form_bounds (K:=K) (j:=j) ha (by omega : a < a+2) le_rfl
  refine (Nat.le_of_dvd (Nat.mul_pos h1.1 h2.1) (shape hr hx)).trans ?_
  rw [ceiling,factor,← mul_pow,sq]
  exact Nat.mul_le_mul h1.2 h2.2

/-- Leaving a full copy of each prime in the modulus makes the
quotient coprime to the modulus. -/
def Guard (g W : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ W → g*p ∣ W

theorem Guard.clean (h : Guard g W) (he : y.gcd W = g) (hW : 0 < W) :
    (y/g).Coprime W := by
  have hg : g ∣ y := he ▸ Nat.gcd_dvd_left _ _
  apply Nat.coprime_of_dvd
  intro q hq hd hw
  have h1 := Nat.dvd_gcd ((Nat.dvd_div_iff_mul_dvd hg).mp hd) (h q hq hw)
  rw [he] at h1
  have hp : 0 < g := he ▸ Nat.gcd_pos_of_pos_right _ hW
  exact hq.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hp (by simpa using h1))

end LambertVariation.Congruence
