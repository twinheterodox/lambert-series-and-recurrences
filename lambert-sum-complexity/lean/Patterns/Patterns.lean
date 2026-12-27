module
public import Patterns.Threshold

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open Scales Signal Prism E257 Words Real
open scoped Classical
variable {A : Set ℕ} {b : ℕ} {θ ε : ℝ}

/-- The ones of the word are precisely the members of J. An order embedding
of Fin h lists h distinct primes in increasing order, with positions from zero. -/
theorem prime_patterns (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    (hq : ¬ Irrational (S A b)) (ht : 0 < θ) (ht' : θ < critical) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ a : ℕ, 1 ≤ a ∧ (a:ℝ) ≤ (k:ℝ)^((2:ℝ)+ε) ∧
      ∃ h : ℕ, h+Ω a ≤ k ∧ ∃ I : Finset (Finset (Fin h)), I.card = B θ k ∧
        (∃ i, ∀ u ∈ I, u.card = i) ∧
        ∀ Z : ℕ, ∀ J ⊆ I, ∃ p : Fin h ↪o ℕ, (∀ i, (p i).Prime ∧ Z < p i) ∧
          ∀ u ∈ I, a*(∏ i ∈ u, p i) ∈ A ↔ u ∈ J := by
  filter_upwards [exceed gt hb hi hq ht ht',small_top he,eventually_ge_atTop (2:ℕ)]
    with k hx hk hl
  obtain ⟨s,hs⟩ := hx
  obtain ⟨a,ha,h,hh,I,hI,hu,hz⟩ := word_alternative (A:=A) (k:=k) (s:=s) (m:=B θ k)
    (fun Z hZ e => hs Z hZ (weaken e (word_cost s hl θ)))
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  refine ⟨a,h1,(Nat.cast_le.mpr h2).trans hk,h,hh,I,hI,hu,?_⟩
  intro Z J hJ
  obtain ⟨w,hw,heq⟩ := hz Z hJ
  obtain ⟨_,p,hp,rfl⟩ := mem_filter.mp hw
  refine ⟨p,hp,fun u h => ?_⟩
  rw [← heq,mem_inter, and_iff_right h,table,mem_filter,and_iff_right (mem_univ _),
    bulk,prod_image (p.injective.injOn)]

#print axioms Patterns.prime_patterns

end Patterns
