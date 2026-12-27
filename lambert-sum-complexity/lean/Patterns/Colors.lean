module
public import Patterns.ColorList

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open Scales Signal Prism E257 Real
open scoped Classical
variable {A : Set ℕ} {b a h : ℕ} {C : Type*}

lemma many_words : ∀ᶠ k : ℕ in atTop, k*k < B 1 k := by
  filter_upwards [(tendsto_sqrt_atTop.comp Box.logNat).eventually (eventually_gt_atTop 2),
    eventually_gt_atTop (1:ℕ)] with k h hk
  have hk1 : (1:ℝ)<k := by exact_mod_cast hk
  have h0 := zero_lt_one.trans hk1
  have hl := log_pos hk1
  change 2 < √(log k) at h
  have he : (k:ℝ)*k < exp (1*(log k*√(log k))) := by
    rw [← log_lt_iff_lt_exp (by positivity),log_mul h0.ne' h0.ne']
    nlinarith
  exact_mod_cast (he.trans_le (Nat.le_ceil _))

/-- Arbitrary rules on increasing prime colors and their multiplicities.
The color classes need not be infinite. -/
theorem ordered_colors (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    [Fintype C] (col : ℕ → C) (rule : List (C × ℕ) → Prop)
    (hr : ∀ n : ℕ, 0 < n → (n ∈ A ↔ rule (record col n))) :
    Irrational (S A b) := by
  by_contra hq
  have hc : 1 < critical := lt_trans (by norm_num) SmallRadix.candidate_constant.1
  obtain ⟨k,⟨a,ha,_,h,hh,I,hI,_,hu⟩,hk,hc'⟩ := ((prime_patterns gt hb hi hq one_pos hc
    one_pos).and (many_words.and (eventually_ge_atTop (Fintype.card C)))).exists
  have hex (J : ↥I.powerset) := hu a _ (mem_powerset.mp J.property)
  choose p hp hw using hex
  let f (J : ↥I.powerset) (i : Fin h) := col (p J i)
  have hf : Function.Injective f := by
    intro J K he
    apply Subtype.ext
    ext u
    by_cases hx : u ∈ I
    · have hpos (T : ↥I.powerset) : 0 < a*(∏ i ∈ u, p T i) :=
        Nat.mul_pos ha (Finset.prod_pos (fun i _ => (hp T i).1.pos))
      rw [← hw J _ hx,← hw K _ hx,hr _ (hpos J),hr _ (hpos K),
        append_record col ha _ (hp J),append_record col ha _ (hp K)]
      have hcol : ∀ i, col (p J i) = col (p K i) := congrFun he
      simp only [hcol]
    · exact iff_of_false (fun h => hx (mem_powerset.mp J.property h))
        (fun h => hx (mem_powerset.mp K.property h))
  have hn := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,card_powerset,hI,Fintype.card_fun,Fintype.card_fin] at hn
  have h1 : Fintype.card C ≤ 2^k := hc'.trans Nat.lt_two_pow_self.le
  have h2 := hn.trans ((Nat.pow_le_pow_left h1 h).trans
    (Nat.pow_le_pow_right (by positivity) (by omega : h ≤ k)))
  rw [← pow_mul] at h2
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).not_ge h2

#print axioms Patterns.ordered_colors

end Patterns
