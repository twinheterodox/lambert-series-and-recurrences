module
public import Patterns.Marks

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Multiple square moduli version of the pin argument of Hong,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {ι : Type} [Fintype ι] {σ : ι → Bool} {d : ι → ℕ}
  {W r r' y j : ℕ} {f : ι → ℕ → ℤ}

def extra (d : ι → ℕ) := ∏ i, (d i)^2

structure Imprint (f : ι → ℕ → ℤ) (L W r r' : ℕ) (d : ι → ℕ) : Prop where
  old : r' ≡ r [MOD W]
  pin : ∀ i, (r':ℤ) ≡ d i - f i L [ZMOD ((d i ^ 2 : ℕ):ℤ)]

namespace Marks
variable (h : Marks A a t Z σ d)
include h

theorem augment (hw : 0 < W) (hz : W ≤ Z) (r L : ℕ) (f : ι → ℕ → ℤ) :
    0 < extra d ∧ W.Coprime (extra d) ∧ Ω (extra d) ≤ 2*t*Fintype.card ι ∧
    ∃ r', Imprint f L W r r' d := by
  have hp (i) : 0 < d i ^ 2 := pow_pos (h.legal i).1 2
  have hc (i) := ((h.legal i).cop hw hz).pow_right 2
  obtain ⟨r',hr,hd⟩ := many_classes hp (h.separate.pow 2) hc r (fun i => d i - f i L)
  refine ⟨prod_pos fun i _ => hp i,Nat.Coprime.prod_right fun i _ => hc i,?_,r',hr,hd⟩
  rw [extra,Ω_prod _ hp]
  calc
    _ ≤ ∑ _i : ι, 2*t := sum_le_sum (fun i _ => by
      rw [Ω_square (h.legal i).1]; exact Nat.mul_le_mul_left _ (h.legal i).2.1)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,mul_comm]

lemma single (g : Imprint f L W r r' d) (hz : 2*tall f H ≤ Z)
    (hl : 1 ≤ L) (hl' : L ≤ H) (hj : 1 ≤ j) (hj' : j ≤ H) {i : ι}
    (hy : At r' (W*extra d) y (f i j)) (v : ι) :
    Nat.gcd y (d v ^ 2) = if f i j = f v L then d v else 1 := by
  have hd : d v ^ 2 ∣ W * extra d :=
    (dvd_prod_of_mem (fun z => d z ^ 2) (mem_univ v)).trans (dvd_mul_left _ _)
  have he := Int.ModEq.trans (hy.of_dvd hd) ((g.pin v).add (Int.ModEq.refl (f i j)))
  split
  · next heq =>
    rw [heq,sub_add_cancel] at he
    rw [(Int.natCast_modEq_iff.mp he).gcd_eq,Nat.gcd_eq_left (dvd_pow_self _ (by decide))]
  next hne =>
    have h3 := Int.modEq_iff_dvd.mp he.symm
    have h4 : (d v:ℤ) ∣ (y:ℤ)-(f i j-f v L) := by
      have hv : (d v:ℤ) ∣ (↑(d v ^ 2 : ℕ):ℤ) := by exact_mod_cast dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)
      convert dvd_add (hv.trans h3) (dvd_refl (d v:ℤ)) using 1; ring
    have hs : (f i j - f v L).natAbs ≤ Z := (Int.natAbs_sub_le (f i j) (f v L)).trans
      ((Nat.add_le_add (below f i hj hj') (below f v hl hl')).trans (by omega))
    have hc := ((h.legal v).cop (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hs).symm
    have h6 := Stage.shifted_coprime h4 hc
    rw [sub_add_cancel,Int.natAbs_natCast] at h6
    exact square_absent h6

theorem read (g : Imprint f L W r r' d) (hz : 2*tall f H ≤ Z)
    (hl : 1 ≤ L) (hl' : L ≤ H) (hj : 1 ≤ j) (hj' : j ≤ H) {i : ι}
    (hu : ∀ v, f i j = f v L → i = v ∧ j = L)
    (hy : At r' (W*extra d) y (f i j)) :
    Spare (extra d) (Nat.gcd y (extra d)) ∧
    Nat.gcd y (extra d) = if j = L then d i else 1 := by
  have hc := h.separate.pow 2
  have he := h.single g hz hl hl' hj hj' hy
  constructor
  · apply hc.spare_prod
    intro v
    rw [he]
    split
    · exact Spare.square _
    exact Spare.one _
  · unfold extra
    rw [hc.gcd_prod,prod_eq_single i]
    · rw [he]
      split
      · next hh => rw [(hu i hh).2,ite_eq_left rfl]
      · next hh => exact (ite_eq_right (show j ≠ L by rintro rfl; contradiction)).symm
    · intro v _ hn
      rw [he,ite_eq_right (fun eq => hn (hu v eq).1.symm)]
    simp

end Marks
end Signal

end Patterns
