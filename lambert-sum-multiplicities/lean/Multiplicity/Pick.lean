module
public import Multiplicity.Choose

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {S : Finset ℕ} {W X J e r h : ℕ} {T : ℝ} {f : ℕ → ℝ}

theorem Sample.pick (s : Sample X W r h J e T S) (hh : 0 < h) (hb : 4*h+1 ≤ X)
    (hw : Clean W r h) (he : 2000000000 < e) (hf : Later W r h f) (ht : Tame f) :
    ∃ x ∈ S, ∀ i ∈ rows h, cost (poly i x+1) ≤ 8*cap f ∧
      Cof (edge T) quota (remPart W i 1 x) := by
  obtain ⟨U,hus,hcu,hu⟩ := s.good he
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr s.nonempty)
  have hn := cap_nn ht
  have hne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp (by linarith : (0:ℝ) < U.card))
  let a := fun x i => cost (poly i x+1)
  have ha : ∑ x ∈ U, ∑ i ∈ rows h, a x i ≤ ∑ _x ∈ U, 8*cap f := by
    rw [sum_comm]
    refine le_trans (sum_le_sum (s:=rows h) (fun i hi =>
      (sum_le_sum_of_subset_of_nonneg (f:=fun x => a x i) hus
        (fun _ _ _ => cost_nn _)).trans (s.discount hi hh hb hf ht))) ?_
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have hr : ((rows h).card:ℝ) ≤ 4 := by exact_mod_cast rows_card h
    calc
      _ ≤ 4*(cap f * (2*U.card)) := mul_le_mul hr (mul_le_mul_of_nonneg_left hcu hn)
        (by positivity) (by norm_num)
      _ = _ := by ring
  obtain ⟨x,hx,hcost⟩ := exists_le_of_sum_le hne ha
  exact ⟨x,hus hx,fun i hi => ⟨(single_le_sum (f:=a x) (fun _ _ => cost_nn _) hi).trans hcost,
    s.cof hi hh hb hw (hus hx) (hu x hx i hi)⟩⟩

def Hit (W r h x : ℕ) (z K : ℝ) : Prop :=
  x.Prime ∧ x ≡ r [MOD W] ∧ ∀ i ∈ rows h,
    Light K (poly i x+1) ∧ ∃ v, Cof z quota v ∧ fixed W r i 1 * v = poly i x+1

theorem sampling (pnt : DyadicPNT) (bv : Maynard) (hw : 0 < W) (hh : 0 < h)
    (hd : h ∣ W) (hr : r.Coprime W) (hc : Clean W r h) (hf : Later W r h f)
    (ht : Tame f) (z : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∃ x, X < x ∧ x < 2*X ∧ Hit W r h x z (8*cap f) := by
  have hz : Tendsto (fun X : ℕ => edge (Real.log X)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0:ℝ) < 1600000))
  filter_upwards [samples pnt bv hw hd hr 2000000000,eventually_ge_atTop (4*h+1),
    hz.eventually (eventually_ge_atTop z)] with X hs hx hy
  obtain ⟨J,e,S,he,s⟩ := hs
  obtain ⟨x,hxx,h⟩ := s.pick hh hx hc he hf ht
  obtain ⟨hp,hl,hu,hm⟩ := s.primes x hxx
  refine ⟨x,hl,hu,hp,hm,fun i hi => ?_⟩
  obtain ⟨hk,hv⟩ := h i hi
  refine ⟨⟨_,(fees _).hasSum,hk⟩,_,hv.weaken hy le_rfl,?_⟩
  rw [← s.fix i 1 hxx,rem_eq]

end
end Multiplicity.Primes
