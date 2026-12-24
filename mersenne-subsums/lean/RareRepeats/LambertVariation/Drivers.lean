module

public import RareRepeats.LambertVariation.Wheel

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

def Far (H z : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ z → H < p

variable {H u j l α a s x y p : ℕ}

theorem Far.mono {L : ℕ} (h : Far H u) (hl : L ≤ H) : Far L u :=
  fun p hp hd => hl.trans_lt (h p hp hd)

theorem Far.unit (hu : Far H u) (hj : 0 < j) (h : j ≤ H) : j.Coprime u :=
  Nat.coprime_of_dvd fun p hp hd hx => (hu p hp hx).not_ge ((Nat.le_of_dvd hj hd).trans h)

theorem Far.separate (h : Far H u) (hs : x ≤ y+H) (ht : y ≤ x+H)
    (hp : Nat.Prime p) (hd : p ∣ u) (he : x ≡ y [MOD p]) : x=y := by
  have hh := h p hp hd
  have he' := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr he)
  by_contra hn
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at he'
  have hx := Nat.le_of_dvd (show 0 < ((y:ℤ)-x).natAbs by omega) he'
  omega

theorem miss (hu : Far H u) (hj : j ≤ H) (hl : l ≤ H) (hne : j ≠ l)
    (hc : α.Coprime u) (ha : a+α*l ≡ u [MOD u^2])
    (hs : s ≡ α*j [MOD u^2]) : (a+s).gcd (u^2) = 1 := by
  apply invertible (hs.add_left a)
  apply Nat.coprime_of_dvd
  intro p hp hd hw
  have e1 := ha.of_dvd (hw.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have e2 := (Nat.modEq_zero_iff_dvd.mpr hd).trans
    (e1.trans (Nat.modEq_zero_iff_dvd.mpr hw)).symm
  have e3 := Nat.ModEq.add_left_cancel' a e2
  have e4 := Nat.ModEq.cancel_left_of_coprime (hc.symm.of_dvd_left hw) e3
  exact hne (hu.separate (by omega) (by omega) hp hw e4)

theorem hit (ha : a+α*j ≡ u [MOD u^2])
    (hs : s ≡ α*j [MOD u^2]) : (a+s).gcd (u^2) = u :=
  prescribed ((hs.add_left a).trans ha)

theorem lag (hl : l < j) (hc : α.Coprime u) (ha : a+α*l ≡ u [MOD u^2])
    (hs : s ≡ α*j [MOD u^2]) : (a+s).gcd (u^2) ∣ (j-l)^2 := by
  let g := (a+s).gcd (u^2)
  have hd : g ∣ u^2 := Nat.gcd_dvd_right _ _
  have he : a+s ≡ u+α*(j-l) [MOD u^2] := calc
    _ ≡ a+α*j [MOD u^2] := hs.add_left _
    _ = a+α*l+α*(j-l) := by
      rw [add_assoc,← mul_add,Nat.add_sub_of_le hl.le]
    _ ≡ _ [MOD u^2] := ha.add_right _
  have h1 : u+α*(j-l) ≡ 0 [MOD g] :=
    (he.of_dvd hd).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left _ _))
  have h2 : (α*(j-l))^2 ≡ u^2 [MOD g] := by
    apply Nat.ModEq.add_left_cancel' (u*(α*(j-l)))
    rw [sq,sq,← add_mul,mul_comm u (α*(j-l)),← add_mul,add_comm (α*(j-l)) u]
    trans 0
    · simpa using h1.mul_right (α*(j-l))
    · simpa using (h1.mul_right u).symm
  rw [mul_pow] at h2
  have h3 := Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact (((hc.pow_right 2).pow_left 2).symm.of_dvd_left hd).dvd_of_dvd_mul_left h3

end LambertVariation.Congruence
