module

public import RareRepeats.LambertVariation.Readout

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

variable {a b m n z W : ℕ}

theorem inv (hc : a.Coprime W) : ∃ x, a*x ≡ 1 [MOD W] := by
  obtain ⟨u,h1,h2⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨x,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h1
  exact ⟨x,h2⟩

def Root (a b W x : ℕ) :=
  x.Coprime W ∧ (W:ℤ) ∣ ((a*x:ℤ)-1)*((b*x:ℤ)-1)

theorem inverse_unit {x : ℕ} (h : a*x ≡ 1 [MOD W]) : x.Coprime W := by
  apply Nat.coprime_of_dvd
  intro p hp hd hw
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd hw).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd a))))

theorem root_mod {x y : ℕ} (h : x ≡ y [MOD W]) (hy : Root a b W y) : Root a b W x := by
  refine ⟨h.gcd_eq.trans hy.1,?_⟩
  have h' := Int.natCast_modEq_iff.mpr h
  exact Int.modEq_zero_iff_dvd.mp
    ((((h'.mul_left (a:ℤ)).sub_right 1).mul ((h'.mul_left (b:ℤ)).sub_right 1)).trans
      (Int.modEq_zero_iff_dvd.mpr hy.2))

theorem zero_factor {x : ℕ} (h : a*x ≡ 1 [MOD W]) : (W:ℤ) ∣ (a*x:ℤ)-1 := by
  simpa using (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm))

theorem make_root (ha : a.Coprime b) (W : ℕ) (hw : 0 < W) : ∃ x, Root a b W x := by
  induction W using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    by_cases hd : p ∣ a
    · have h2 := (hp.coprime_iff_not_dvd.mpr (fun hb =>
        hp.not_dvd_one ((show a.gcd b = 1 from ha) ▸ Nat.dvd_gcd hd hb))).symm
      obtain ⟨x,hx⟩ := inv (h2.pow_right n)
      exact ⟨x,inverse_unit hx,dvd_mul_of_dvd_right (zero_factor hx) _⟩
    · obtain ⟨x,hx⟩ := inv ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right n)
      exact ⟨x,inverse_unit hx,dvd_mul_of_dvd_left (zero_factor hx) _⟩
  | coprime u v hu hv hc ih ij =>
    obtain ⟨x,hx⟩ := ih (by omega)
    obtain ⟨y,hy⟩ := ij (by omega)
    obtain ⟨w,h1,h2⟩ := Nat.chineseRemainder hc x y
    obtain ⟨ha,hd⟩ := root_mod h1 hx
    obtain ⟨hb,he⟩ := root_mod h2 hy
    refine ⟨w,ha.mul_right hb,?_⟩
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    apply hc.mul_dvd_of_dvd_of_dvd
    · rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hd
    · rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at he

end LambertVariation.Congruence
