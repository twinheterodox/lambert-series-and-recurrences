module
public import Multiplicity.Rows

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter
noncomputable section

structure Sample (X W r h J e : ℕ) (T : ℝ) (S : Finset ℕ) : Prop where
  big : 1 < T
  log : exp T = X
  pos : 0 < W
  width : (W:ℝ) ≤ edge T
  length : T ≤ (J:ℝ)^10
  depth : 0 < J
  extra : e.Prime
  hh : h ∣ W
  primes : ∀ x ∈ S, x.Prime ∧ X < x ∧ x < 2*X ∧ x ≡ r [MOD W]
  nonempty : S.Nonempty
  bound : classes S W T
  avoids : ∀ x ∈ S, ∀ i ∈ rows h, ∀ j, 0 < j → j ≤ J →
    ∀ p : ℕ, p.Prime → 16*j < p → (p:ℝ) ≤ Z T 8 J j → p ∣ poly i x+j → p ∣ W*e

variable {F : Distribution} {W J X r h e : ℕ} {γ T : ℝ} {S : Finset ℕ}

theorem Input.sample (g : Input W J X T γ F) (hh : h ∣ W) (hr : r.Coprime W) :
    ∃ S, Sample X W r h J F.e T S := by
  let R := bans T J W F.e h
  let s := bands T 8 J
  let S := sift (primes X) W r R (remove s W)
  have sc := g.scale
  have ht := zero_lt_one.trans sc.big
  have hn : 0 < 8 := by decide
  have h₀ := setting ht sc.pos hh F
  have hv := h₀.adm.chain_valid ht hn sc.pos (show 0<1 by decide) (show 1+2*J ≤ 2*J+1 by omega)
  have hl : loss s ≤ 1/4 := (chain_loss T 8 J 1 (2*J)).trans (by norm_num)
  obtain ⟨hm,hs⟩ := g.lower h₀ hr
  rw [g.eq] at hm hs
  have hz : edge T ≤ X := by rw [← g.expT,edge,exp_le_exp]; linarith
  have hc : ∀ p ∈ mods s, (p:ℝ) ≤ edge T := by
    intro p hp
    rw [← edge_eq sc.pos]
    exact ((chain_mem ht hn sc.pos (show 0<1 by decide)).mp hp).2.2
  have hp : ∀ x ∈ S, x.Prime ∧ X < x ∧ x < 2*X ∧ x ≡ r [MOD W] := by
    intro x hx
    obtain ⟨hx,hm',_⟩ := mem_filter.mp hx
    obtain ⟨hx,hxp⟩ := mem_filter.mp hx
    exact ⟨hxp,(mem_Ioo.mp hx).1,(mem_Ioo.mp hx).2,hm'⟩
  refine ⟨S,sc.big,g.expT,g.pos,sc.wide,sc.long,sc.pos,g.prime,hh,hp,
    card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by unfold level; positivity) hs)),
    class_primes hv hl g.pos ht (fun _ _ => bans_zero _) sc.wide hz
      (fun _ => sc.cover) hc (h₀.adm.bounds hn sc.pos sc.room).2 hm hs,?_⟩
  intro x hx i hi j hj hj' p hpr hlow hhigh hdiv
  by_contra hd
  have hact : j ∈ active T 8 J (W*F.e) p :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hlow,hhigh,hd⟩
  have hmax : (p:ℝ) ≤ edge T := by
    rw [← edge_eq sc.pos]
    exact hhigh.trans (Z_anti ht hn sc.pos (show 0<1 by decide) hj)
  have hpm : p ∈ mods (remove s W) := by
    rw [mods_remove,List.mem_filter,keep,decide_eq_true_eq]
    exact ⟨sc.cover hpr hmax,(hpr.coprime_iff_not_dvd.mpr
      (fun h => hd (dvd_mul_of_dvd_left h _))).symm⟩
  have hlt := lt_of_le_of_lt (Nat.cast_le.mp (hmax.trans hz)) (hp x hx).2.1
  have hnd : x%p ≠ 0 := fun he => (hpr.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes hpr (hp x hx).1).mpr hlt.ne)) (Nat.dvd_of_mod_eq_zero he)
  exact (mem_filter.mp hx).2.2 p hpm (mem_erase.mpr ⟨hnd,
    mem_biUnion.mpr ⟨j,hact,bad_mem hi hpr hdiv⟩⟩)

theorem samples (pnt : DyadicPNT) (bv : Maynard) (hw : 0 < W) (hh : h ∣ W)
    (hr : r.Coprime W) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ J e S, B < e ∧ Sample X W r h J e (log X) S := by
  filter_upwards [inputs pnt bv hw B] with X hx
  obtain ⟨γ,F,g,he⟩ := hx
  obtain ⟨S,hS⟩ := g.sample hh hr
  exact ⟨_,_,S,he,hS⟩

end
end Multiplicity.Primes
