module
public import Multiplicity.Split

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {d D U B V h r W a b c t : ℕ} {z : ℝ}

def modulus (U B V h : ℕ) := U*B*V^2*h

structure Frame (D d U B V h r : ℕ) : Prop extends Split D d U B where
  v : 0 < V
  cop : (U*B).Coprime (V^2)
  free : ∀ a : ℕ, 0 < a → a ≤ 5 → a.Coprime (V^2)
  prime : h.Prime
  sep : (U*B*V^2).Coprime h
  first : h ≡ d-1 [MOD U]
  second : h ≡ 1 [MOD B]
  mark : 4*h ≡ V-1 [MOD V^2]
  unit : r.Coprime (modulus U B V h)
  start : r ≡ 1 [MOD U*B]
  mid : r ≡ 2 [MOD V^2]
  last : r ≡ 1 [MOD h]

theorem rough_unit (hv : rough z V) (ha : 0 < a) (hz : (a:ℝ) ≤ z) : a.Coprime (V^2) := by
  refine (Nat.coprime_of_dvd fun p hp hpa hpv => ?_).pow_right _
  exact (hv p hp hpv).not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd ha hpa)).trans hz)

theorem Split.frame (s : Split D d U B) (hv : Cof z t V)
    (hu : ((U*B:ℕ):ℝ) ≤ z) (hz : 5 ≤ z) :
    ∃ h r, Frame D d U B V h r := by
  have hf : ∀ a : ℕ, 0 < a → a ≤ 5 → a.Coprime (V^2) := fun a ha h =>
    rough_unit hv.rough ha ((Nat.cast_le.mpr h).trans (by simpa using hz))
  have hp := hv.pos
  have hc := rough_unit hv.rough s.pos hu
  obtain ⟨a,ha,ha₁,ha₂⟩ := unitPair s.left (Nat.coprime_one_left B) s.pair
  have hm : (V-1).Coprime V :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ V)).mpr (Nat.coprime_one_left _)
  obtain ⟨b,hb,hv'⟩ := solve (pow_pos hp 2) (hf 4 (by decide) (by decide)) (hm.pow_right 2)
  obtain ⟨w,hw,hw₁,hw₂⟩ := unitPair ha hb hc
  have hn := Nat.mul_pos s.pos (pow_pos hp 2)
  obtain ⟨h,hgt,hh,hhw⟩ := Nat.forall_exists_prime_gt_and_modEq (U*B*V^2) hn.ne' hw
  have hs := (hh.coprime_iff_not_dvd.mpr (fun hd => hgt.not_ge (Nat.le_of_dvd hn hd))).symm
  obtain ⟨x,hx,hx₁,hx₂⟩ := unitPair (Nat.coprime_one_left _) (hf 2 (by decide) (by decide)) hc
  obtain ⟨r,hr,hr₁,hr₂⟩ := unitPair hx (Nat.coprime_one_left _) hs
  have h₁ := (hhw.of_dvd (dvd_mul_right _ _)).trans hw₁
  have h₂ := hr₁.of_dvd (dvd_mul_right (U*B) _)
  exact ⟨h,r,s,hp,hc,hf,hh,hs,(h₁.of_dvd (dvd_mul_right _ _)).trans ha₁,
    (h₁.of_dvd (dvd_mul_left _ _)).trans ha₂,
    (((hhw.of_dvd (dvd_mul_left _ _)).trans hw₂).mul_left 4).trans hv',
    hr,h₂.trans hx₁,(hr₁.of_dvd (dvd_mul_left _ _)).trans hx₂,hr₂⟩

theorem Frame.width (g : Frame D d U B V h r) : 0 < modulus U B V h :=
  Nat.mul_pos (Nat.mul_pos g.pos (pow_pos g.v _)) g.prime.pos

theorem Frame.periodic (g : Frame D d U B V h r) {p : ℕ} (hp : p ≡ r [MOD modulus U B V h]) :
    p ≡ 1 [MOD D] := by
  apply Nat.ModEq.of_dvd g.period
  exact (hp.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans g.start

end
end Multiplicity.Primes
