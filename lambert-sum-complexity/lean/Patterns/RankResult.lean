module
public import Patterns.VariableCount

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}
variable {A : Set ℕ} {θ : ℝ}

theorem upper (h : Missing A Z k (B θ k) (B (θ/2) k)) (hz : top k ≤ Z) (hk : 5 ≤ k)
    (s : ℕ) : Cap A Z k s (Scales.limit k s θ) := by
  intro ι _ _ p a e G hg
  by_cases g : G.Nonempty
  · obtain ⟨v,hv⟩ := g
    obtain ⟨R,_,hl,hp,_⟩ := (hg v hv).witness
    have hL : (labels p).card ≤ k := (card_le_card (labels_in hp)).trans (by omega)
    obtain ⟨H,hH⟩ := e.split
    refine (image_bound h hz e hg hL H).trans ((Nat.pow_le_pow_left
      (base_bound (by omega)) _).trans ?_)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    refine (Nat.mul_le_mul_left _ (var_count (by omega) hL e hH _ _)).trans ?_
    rw [← mul_assoc (5*k)]
    exact Nat.mul_le_mul_right _ (overhead hk)
  · rw [not_nonempty_iff_eq_empty.mp g,card_empty]; exact Nat.zero_le _

theorem missing
    (h : ¬ ∃ a ∈ Icc 1 (top k), ∃ r t : Fin (k+1), ∀ Z, Example A Z k a r t m n) :
    ∀ᶠ Z : ℕ in atTop, Missing A Z k m n := by
  apply (eventually_all_finset (Icc 1 (top k))).mpr
  intro a ha
  apply eventually_all.mpr
  intro r
  apply eventually_all.mpr
  intro t
  have hh : ¬ ∀ Z, Example A Z k a r t m n := fun he => h ⟨a,ha,r,t,he⟩
  obtain ⟨Z,hZ⟩ := not_forall.mp hh
  filter_upwards [eventually_ge_atTop Z] with z hz he
  obtain ⟨D,E,hD,hE,hc,hd,he',hw,ht⟩ := he
  exact hZ ⟨D,E,hD,hE,hc,fun q hq => hz.trans_lt (hd q hq),
    fun q hq => hz.trans_lt (he' q hq),hw,ht⟩

end Rigidity

open E257 Rigidity Scales Signal Real
variable {A : Set ℕ} {b : ℕ} {θ ε : ℝ}

/-- The same multiplier and the same two divisor layers work above every
prime cutoff. Edits are counted entry by entry over the complex numbers. -/
theorem robust_rank (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    (hq : ¬ Irrational (S A b)) (ht : 0 < θ) (ht' : θ < critical) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ a : ℕ, 1 ≤ a ∧ (a:ℝ) ≤ (k:ℝ)^((2:ℝ)+ε) ∧
      ∃ r t : ℕ, ∀ Z, Example A Z k a r t (B θ k) (B (θ/2) k) := by
  filter_upwards [exceed gt hb hi hq ht ht',small_top he,eventually_ge_atTop (5:ℕ)]
    with k hx hk hl
  obtain ⟨s,hs⟩ := hx
  by_contra hn
  have hf : ¬ ∃ a ∈ Icc 1 (top k), ∃ r t : Fin (k+1),
      ∀ Z, Example A Z k a r t (B θ k) (B (θ/2) k) := by
    rintro ⟨a,ha,r,t,h⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp ha
    exact hn ⟨a,h1,(Nat.cast_le.mpr h2).trans hk,r,t,h⟩
  obtain ⟨Z,hz,hm⟩ := ((eventually_ge_atTop (top k)).and (missing hf)).exists
  exact hs Z hz (Rigidity.upper hm hz hl s)

#print axioms Patterns.robust_rank

end Patterns
