module
public import Patterns.OldClass

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- The exact-valuation argument adapts C. M. Hong's StageClass257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0), to prime labels
   indexed by a trimmed set, a general step and a scaled old class. -/
namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}

def seen (T : Finset (StringAt ↥S K)) (m B α Δ : ℕ) (x z : ℤ) :=
  (univ : Finset ↥T).filter fun v => output S K m B α Δ x v.val = z

namespace Chosen
variable (d : Chosen S K H m R A B Λ W Z s α Δ)
include d
variable {f : ℕ → ℤ} {w : ↥T}

lemma at_label (g : Joined T m B α Δ W r r')
    (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ H)
    (hy : At r' (W * add T m B α Δ) y (output S K m B α Δ (f j) w.val)) (v : ↥T) :
    let b := label T m B α Δ v
    let o := output S K m B α Δ (f j)
    Nat.gcd y (b^2) = if o v.val = o w.val then b else 1 := by
  intro b o
  let n : ℤ := y - o w.val
  have hd : b^2 ∣ W * add T m B α Δ :=
    (dvd_prod_of_mem (fun i => label T m B α Δ i ^ 2) (mem_univ v)).trans (dvd_mul_left _ _)
  have hn : (b:ℤ)^2 ∣ n - Δ*V K m B (gen S) v.val := by
    have h1 := hy.of_dvd hd
    unfold At at h1
    have h2 : n ≡ r' [ZMOD ((b^2:ℕ):ℤ)] :=
      (h1.sub (Int.ModEq.refl (o w.val))).trans (by change _ + o w.val - o w.val ≡ _ [ZMOD _]; rw [add_sub_cancel_right])
    rw [Nat.cast_pow] at h2
    exact Int.modEq_iff_dvd.mp ((h2.trans (g.fresh v)).symm)
  have hb := d.sz.basis.high
  have h1 := hr.close d.hk d.sz.basis d.sz.room hj hj'
  have hnz : f j ≠ 0 := by
    have hh : (B:ℤ) ≤ j*(B:ℤ) := le_mul_of_one_le_left hb.le (by omega)
    have := (abs_le.mp (show |f j-j*(B:ℤ)| ≤ _ from le_rfl)).1
    omega
  have hh := (d.sz.shift d.hk hr hj hj').mono
    (by have := d.sz.large2; omega) (by decide : 3 ≤ 11)
  let t := proj K m B (f j) (gen S) w.val - proj K m B (f j) (gen S) v.val
  have hw := g.inside w.property
  have hv := g.inside v.property
  have hsub : t.natAbs ≤ A^11 :=
    (d.sz.proj_bound hw d.hk hr hj hj').diff
      (d.sz.proj_bound hv d.hk hr hj hj') d.sz.large2
  have he : o w.val - o v.val = Δ*t := by unfold o output t; ring
  have he' : (y:ℤ) = n + ((b:ℤ)*f j - Δ*V K m B (gen S) v.val) + Δ*t := by
    rw [show (b:ℤ)*f j - Δ*V K m B (gen S) v.val = o v.val from (d.out hv _).symm]
    unfold n; linarith
  rcases Stage.competitor (d:=b) (Δ:=Δ) (d.rough hv) (d.cop hv) hnz hh.abs hn he' hsub
    with ⟨ht,q,hq,hcop⟩|⟨ht,hcop⟩
  · rw [ite_eq_left (sub_eq_zero.mp (show o w.val - o v.val = 0 by rw [he,ht,mul_zero])).symm]
    exact square_exact hq hcop
  · rw [Int.natAbs_natCast] at hcop
    have hne : o v.val ≠ o w.val := Ne.symm (sub_ne_zero.mp (by
      rw [he]; exact mul_ne_zero (by exact_mod_cast d.hd.ne') ht))
    rw [ite_eq_right hne]
    exact square_absent hcop

theorem exact (g : Joined T m B α Δ W r r')
    (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ H)
    (hy : At r' (W * add T m B α Δ) y (output S K m B α Δ (f j) w.val)) :
    let o := output S K m B α Δ (f j)
    let D := seen T m B α Δ (f j) (o w.val)
    Spare (add T m B α Δ) (Nat.gcd y (add T m B α Δ)) ∧
    Nat.gcd y (add T m B α Δ) = ∏ v ∈ D, label T m B α Δ v := by
  have hc := (d.pair g.inside).pow 2
  constructor
  · apply hc.spare_prod
    intro i
    rw [d.at_label g hr hj hj' hy i]
    split
    · exact Spare.square _
    · exact Spare.one _
  · unfold add
    rw [hc.gcd_prod]
    dsimp only [seen]
    rw [prod_filter]
    exact prod_congr rfl fun i _ => d.at_label g hr hj hj' hy i

end Chosen
end Prism

end Patterns
