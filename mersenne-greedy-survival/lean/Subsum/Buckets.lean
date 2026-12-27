module
public import Subsum.Cut

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {m G L D z v w u g h e f V : ℕ}

theorem digit_gap (he : v+e = g*u) (hf : w+f = h*u)
    (hb : e ≤ G*L) (hc : f ≤ G*L) (hh : v ≡ w [MOD D])
    (ht : g < h) (hx : g/G = h/G) (hu : m < u) (hp : 0 < G) :
    exceptional D G L m u := by
  have hk := Nat.mod_lt h hp
  have hg := Nat.mod_add_div g G
  rw [hx] at hg
  have hi := Nat.mod_add_div h G
  refine ex_mk hu (k:=h-g) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (z:=G*L+L+f-e) ?_ (by omega)
  apply Nat.ModEq.add_left_cancel' v
  have hm := Nat.mul_le_mul_right u ht.le
  rw [Nat.sub_mul]
  convert hh.symm.add_right (G*L+L+f-e) using 1; omega

theorem residue_unique (h : v ≡ w [MOD D]) (h₀ : v < w+D) (h₁ : w < v+D) :
    v = w := by
  rcases le_total v w with hv|hv
  · have hp := (Nat.modEq_iff_dvd' hv).mp h
    by_contra hg
    have := Nat.le_of_dvd (by omega) hp
    omega
  · have hp := (Nat.modEq_iff_dvd' hv).mp h.symm
    by_contra hg
    have := Nat.le_of_dvd (by omega) hp
    omega

open scoped Classical

def slot (D G L u z v : ℕ) := G*L ≤ v ∧ v+L ≡ z [MOD D] ∧
  ∃ g ≥ G, ∃ e ≤ G*L, v+e = g*u

theorem bucket (hu : m < u) (hn : ¬exceptional D G L m u) (hp : 0 < G)
    (hs : G*L ≤ m) (hd : m < D) (V z : ℕ) :
    #((Icc 1 V).filter (slot D G L u z)) ≤ 2*V/(G*u) := by
  classical
  let S := (Icc 1 V).filter (slot D G L u z)
  have h₀ (v) (hv : v ∈ S) : ∃ g ≥ G, ∃ e ≤ G*L, v+e = g*u :=
    (mem_filter.mp hv).2.2.2
  choose! g hg e hb he using h₀
  have h₁ (v) (hv : v ∈ S) := (mem_filter.mp hv).2.2.1
  have hvu : 0 < u := by omega
  suffices #S ≤ #(Icc 1 (2*V/(G*u))) by simpa using this
  refine card_le_card_of_injOn (fun v => g v / G) ?_ ?_
  · intro v hv
    have hv' := (mem_Icc.mp (mem_filter.mp hv).1).2
    have hh := hg v hv
    have hx := hb v hv
    have hy := he v hv
    have hlow := (mem_filter.mp hv).2.1
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using hh),
      (Nat.le_div_iff_mul_le (Nat.mul_pos hp hvu)).mpr ?_⟩
    rw [← mul_assoc,mul_comm (g v/G) G]
    exact (Nat.mul_le_mul_right _ (Nat.mul_div_le (g v) G)).trans (by omega)
  · intro v hv w hw h
    have hh : v ≡ w [MOD D] :=
      Nat.ModEq.add_right_cancel' L ((h₁ v hv).trans (h₁ w hw).symm)
    rcases lt_trichotomy (g v) (g w) with ht|ht|ht
    · exact (hn (digit_gap (he v hv) (he w hw) (hb v hv) (hb w hw) hh ht h hu hp)).elim
    · have hf := he v hv
      rw [ht] at hf
      have := he w hw
      have := hb v hv
      have := hb w hw
      exact residue_unique hh (by omega) (by omega)
    · exact (hn (digit_gap (he w hw) (he v hv) (hb w hw) (hb v hv) hh.symm ht h.symm hu hp)).elim

end Subsum
