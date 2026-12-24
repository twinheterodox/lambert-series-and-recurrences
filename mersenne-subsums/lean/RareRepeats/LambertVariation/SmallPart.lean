module

public import RareRepeats.LambertVariation.SmallWheel

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

variable {a x W r K j p : ℕ}

theorem offset (W k v : ℕ) (hw : 0 < W) : ∃ r, r+k ≡ v [MOD W] := by
  have hh := (Nat.mod_modEq k W).symm.add_left (W-k%W)
  rw [Nat.sub_add_cancel (Nat.mod_lt _ (by omega : 0 < W)).le] at hh
  refine ⟨v+(W-k%W),?_⟩
  rw [add_assoc]
  simpa using (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl W))).add_left v

def form (a u K j : ℕ) : ℤ := a+(u:ℤ)*((j:ℤ)-K)

theorem form_eq (hr : r+K ≡ a*x [MOD W]) (u : ℕ) :
    form a u K j ≡ u*((r:ℤ)+j) - a*((u:ℤ)*x-1) [ZMOD ↑((r+j).gcd W)] := by
  have h := Int.natCast_modEq_iff.mpr (hr.of_dvd (Nat.gcd_dvd_right (r+j) W))
  rw [Nat.cast_add,Nat.cast_mul] at h
  rw [show form a u K j = (u:ℤ)*(r+j)-a*(u*x-1)-u*((r:ℤ)+K)+u*(a*x) by
    unfold form;ring]
  have he := (h.symm.mul_left (u:ℤ)).add_left
    ((u:ℤ)*(r+j)-a*(u*x-1)-u*((r:ℤ)+K))
  rwa [sub_add_cancel] at he

theorem shape (hr : r+K ≡ a*x [MOD W]) (hx : Root (a+1) (a+2) W x) :
    (r+j).gcd W ∣ (form a (a+1) K j).natAbs * (form a (a+2) K j).natAbs := by
  let g := (r+j).gcd W
  have hz : (r:ℤ)+j ≡ 0 [ZMOD (g:ℤ)] := by
    rw [← Nat.cast_add,Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast]
    exact Nat.gcd_dvd_left _ _
  have h (u : ℕ) : form a u K j ≡ -(a:ℤ)*((u:ℤ)*x-1) [ZMOD (g:ℤ)] := by
    apply (form_eq hr u).trans
    simpa only [mul_zero,zero_sub,neg_mul] using
      ((hz.mul_left (u:ℤ)).sub_right ((a:ℤ)*((u:ℤ)*x-1)))
  have hh := (h (a+1)).mul (h (a+2))
  rw [← Int.natAbs_mul,← Int.natAbs_natCast ((r+j).gcd W),Int.natAbs_dvd_natAbs]
  apply Int.modEq_zero_iff_dvd.mp
  refine hh.trans (Int.modEq_zero_iff_dvd.mpr ?_)
  rw [mul_mul_mul_comm]
  exact dvd_mul_of_dvd_right ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans hx.2) _

end LambertVariation.Congruence
