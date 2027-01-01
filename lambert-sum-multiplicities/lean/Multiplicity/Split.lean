module
public import Multiplicity.Pick
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {d D U B V h r W a b c : ℕ}

theorem coprime_part (hD : 0 < D) (d : ℕ) :
    ∃ U B, D = U*B ∧ d.Coprime B ∧ ∀ p : ℕ, p.Prime → p ∣ U → p ∣ d := by
  let S := D.divisors.filter fun b => d.Coprime b
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hD.ne',Nat.coprime_one_right d⟩⟩
  let B := S.max' hs
  obtain ⟨hb,hc⟩ := mem_filter.mp (show B ∈ S from max'_mem _ _)
  obtain ⟨U,hu⟩ := Nat.dvd_of_mem_divisors hb
  refine ⟨U,B,hu.trans (mul_comm _ _),hc,fun p hp hd => ?_⟩
  by_contra hn
  have hpb : B*p ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨hu.symm ▸ Nat.mul_dvd_mul_left _ hd,hD.ne'⟩,Nat.coprime_mul_iff_right.mpr
      ⟨hc,(hp.coprime_iff_not_dvd.mpr hn).symm⟩⟩
  exact (lt_mul_of_one_lt_right (Nat.pos_of_mem_divisors hb) hp.one_lt).not_ge (le_max' S _ hpb)

structure Split (D d U B : ℕ) : Prop where
  pos : 0 < U*B
  even : 2 ∣ d
  large : 0 < d
  square : d^2 ∣ U
  small : ∀ p : ℕ, p.Prime → p ≤ 16 → p ∣ U*B
  period : D ∣ U*B
  pair : U.Coprime B
  right : d.Coprime B
  left : (d-1).Coprime U

theorem splitBase (hD : 0 < D) (hd : 0 < d) (he : 2 ∣ d) :
    ∃ U B, Split D d U B := by
  let N := D*Nat.factorial 16
  have hn : 0 < N := Nat.mul_pos hD (Nat.factorial_pos _)
  obtain ⟨U,B,hu,hc,hp⟩ := coprime_part hn d
  have ha : d^2*N = (d^2*U)*B := by rw [hu,mul_assoc]
  have hq : (d-1).Coprime d :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ d)).mpr (Nat.coprime_one_left _)
  have hpb : U.Coprime B := Nat.coprime_of_dvd fun p hpr hpu =>
    hpr.coprime_iff_not_dvd.mp (hc.of_dvd_left (hp p hpr hpu))
  refine ⟨d^2*U,B,ha ▸ (show 0 < d^2*N by positivity),he,hd,dvd_mul_right _ _,?_,?_,
    Nat.coprime_mul_iff_left.mpr ⟨hc.pow_left _,hpb⟩,hc,
    Nat.coprime_mul_iff_right.mpr ⟨hq.pow_right _,?_⟩⟩
  · intro p hpr hle
    rw [← ha]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.dvd_factorial hpr.pos hle) _) _
  · rw [← ha]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact Nat.coprime_of_dvd fun p hpr hpd hpu =>
    hpr.coprime_iff_not_dvd.mp (hq.of_dvd_left hpd) (hp p hpr hpu)

theorem unitMod (ha : a ≡ b [MOD W]) (hc : b.Coprime W) : a.Coprime W :=
  ha.gcd_eq.trans hc

theorem unitPair (h : a.Coprime U) (k : b.Coprime B) (hc : U.Coprime B) :
    ∃ m, m.Coprime (U*B) ∧ m ≡ a [MOD U] ∧ m ≡ b [MOD B] := by
  obtain ⟨m,hm,hn⟩ := Nat.chineseRemainder hc a b
  exact ⟨m,Nat.coprime_mul_iff_right.mpr ⟨unitMod hm h,unitMod hn k⟩,hm,hn⟩

theorem solve (hw : 0 < W) (ha : a.Coprime W) (hb : b.Coprime W) :
    ∃ m, m.Coprime W ∧ a*m ≡ b [MOD W] := by
  let : NeZero W := ⟨hw.ne'⟩
  let m := ((a:ZMod W)⁻¹ * b).val
  have he : a*m ≡ b [MOD W] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    unfold m
    rw [ZMod.natCast_zmod_val,← mul_assoc,ZMod.coe_mul_inv_eq_one _ ha,one_mul]
  exact ⟨m,(Nat.coprime_mul_iff_left.mp (unitMod he hb)).2,he⟩

end
end Multiplicity.Primes
