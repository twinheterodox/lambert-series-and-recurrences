module
public import Multiplicity.Discount

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {S : Finset ℕ} {i : Row} {W X J e r h x : ℕ} {T : ℝ} {f : ℕ → ℝ}

def Clean (W r h : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → p ≤ 16 → p ∣ W) ∧ ∀ i ∈ rows h, fixed W r i 1 ^ 2 ∣ W

def quota : ℕ := 4800000

theorem Sample.cof (s : Sample X W r h J e T S) (hi : i ∈ rows h)
    (hh : 0 < h) (hb : 4*h+1 ≤ X) (hw : Clean W r h) (hx : x ∈ S)
    (he : (e:ℝ) ≤ edge T → ¬ e ∣ remPart W i 1 x) :
    Cof (edge T) quota (remPart W i 1 x) := by
  have hp := Nat.pos_of_dvd_of_pos (rem_dvd W i 1 x) (Nat.succ_pos _)
  have hr : rough (edge T) (remPart W i 1 x) := by
    intro p hpr hpd
    by_contra! hle
    have hd := hpd.trans (rem_dvd _ _ _ _)
    have hW : p ∣ W := by
      rcases le_or_gt p 16 with hl|hl
      · exact hw.1 p hpr hl
      have ha := s.small hi (by decide : 0 < 1) hx hpr (by omega)
        (by simpa [limit,edge] using hle) hd
      rcases hpr.dvd_mul.mp ha with hv|hv
      · exact hv
      have hpe := (Nat.prime_dvd_prime_iff_eq hpr s.extra).mp hv
      subst p
      exact False.elim (he hle hpd)
    let g := (poly i x+1).gcd W
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ s.pos
    have hq : g^2 ∣ W := by unfold g; rw [s.fix i 1 hx]; exact hw.2 i hi
    have hgp : g*p ∣ g := Nat.dvd_gcd
      ((Nat.mul_dvd_mul_left _ hpd).trans (dvd_of_eq (rem_eq W i 1 x)))
      ((Nat.mul_dvd_mul_left g (Nat.dvd_gcd hd hW)).trans (by rwa [← sq]))
    exact (lt_mul_of_one_lt_right hg hpr.one_lt).not_ge (Nat.le_of_dvd hg hgp)
  refine ⟨hp,hr,?_⟩
  have ht := s.big
  have hq := rough_length hp.ne' (show rough (exp (T/1600000)) _ from hr)
  have hsize := (Nat.le_of_dvd (Nat.succ_pos _) (rem_dvd W i 1 x)).trans
    (s.size hi hh hx hb le_rfl (by omega : 1 ≤ X))
  have hu := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hsize)
  rw [Nat.cast_pow,← s.log,log_pow,log_exp] at hu
  unfold quota E257.Ω
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (mul_le_mul_iff_left₀ (show 0 < T by linarith)).mp
  push_cast at *
  linarith

theorem Sample.good (s : Sample X W r h J e T S) (he : 2000000000 < e) :
    ∃ U ⊆ S, (S.card:ℝ) ≤ 2*U.card ∧
      ∀ x ∈ U, ∀ i ∈ rows h, (e:ℝ) ≤ edge T → ¬ e ∣ remPart W i 1 x := by
  by_cases hle : (e:ℝ) ≤ edge T
  · let bad := fun i => S.filter fun x => e ∣ remPart W i 1 x
    let B := (rows h).biUnion bad
    have hr : ((rows h).card:ℝ) ≤ 4 := by exact_mod_cast rows_card h
    have hc : (B.card:ℝ) ≤ 4*(S.card/8:ℝ) := by
      refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s:=rows h) (t:=bad))) ?_
      rw [Nat.cast_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun i _ => ?_
      have hb := s.frequency i (show 0<1 by decide) s.extra.pos
        (hle.trans (by rw [edge,level,exp_le_exp]; linarith [s.big]))
      rw [tau_prime s.extra,Nat.cast_one] at hb
      have he' : (2000000000:ℝ) ≤ e := by exact_mod_cast he.le
      have hh := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) (bad i).card)
      change ((bad i).card:ℝ)*e ≤ _ at hb
      linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    refine ⟨S \ B,sdiff_subset,?_,fun x hx i hi _ hd =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hd⟩⟩)⟩
    have hsub : S ⊆ (S \ B) ∪ B := by intro z hz; by_cases h : z ∈ B <;> simp [hz,h]
    have hn := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hn
    linarith
  exact ⟨S,Subset.rfl,by linarith [Nat.cast_nonneg (α:=ℝ) S.card],fun _ _ _ _ hl => False.elim (hle hl)⟩

end
end Multiplicity.Primes
