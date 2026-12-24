module

public import RareRepeats.LambertVariation.Threshold

@[expose] public section
noncomputable section
namespace LambertVariation.Regime
open Finset Real Filter Sieve
open scoped Classical

variable {R : Regime} {f : ℕ → ℤ} {b d : ℕ}

structure Supply (S : Source R f) (b d : ℕ) where
  t : ℕ
  k : ℕ
  D : ℕ
  lower : R.Rich (S.reach b t d)
  upper : ∀ᶠ i in R.along, ∃ E : Finset ℕ, E.card ≤ D ∧
    ∀ v, R.ready i k E v → ¬ S.stop b t d v

namespace Source
variable (S : Source R f) (A : Sequence b f)

include A in
theorem unbounded (m : ℕ) : ∃ d ≥ m, Nonempty (Supply S b d) := by
  obtain ⟨t,h⟩ := S.initial A (m+4)
  obtain ⟨e,u,he,hr,hx⟩ := S.balance A (m+4) t (by omega) h
  obtain ⟨k,D,hk⟩ := scarce hx
  exact ⟨e,by omega,⟨⟨u,k,D,hr,hk⟩⟩⟩

end Source

namespace Supply
variable {S : Source R f} (B : Supply S b d)

theorem family (I : Finset ℕ) (k D : ℕ) :
    ∀ᶠ i in R.along, ∀ E : Finset ℕ, E.card ≤ D →
      ∃ v : ℕ → ℕ, (∀ r ∈ I, R.ready i k E (v r) ∧ S.reach b B.t d (v r)) ∧
        ∀ r ∈ I, ∀ s ∈ I, r ≠ s → Disjoint (v r).primeFactors (v s).primeFactors := by
  induction I using Finset.induction_on generalizing D with
  | empty => exact Eventually.of_forall fun i _ _ => ⟨fun _ => 0,by simp⟩
  | @insert r I h ih =>
    filter_upwards [B.lower k D,ih (D+2^B.t)] with i hi hj E hE
    obtain ⟨u,hu,hr⟩ := hi E hE
    obtain ⟨v,hv,hd⟩ := hj (E ∪ u.primeFactors)
      ((card_union_le _ _).trans (Nat.add_le_add hE ((support_le u).trans hr.1)))
    let w (s : ℕ) := if s=r then u else v s
    have hw : w r = u := by simp [w]
    have he (s) (hs : s ∈ I) : w s = v s := ite_eq_right (by rintro rfl;contradiction)
    have hx (s) (hs : s ∈ I) : Disjoint (w s).primeFactors (w r).primeFactors := by
      rw [he s hs,hw]
      exact (hv s hs).1.1.2.1.mono_right subset_union_right
    refine ⟨w,?_,?_⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl|hs
      · rw [hw]; exact ⟨hu,hr⟩
      rw [he _ hs]
      obtain ⟨⟨⟨h1,h2,h3⟩,h4⟩,h5⟩ := hv _ hs
      exact ⟨⟨⟨h1,h2.mono_right subset_union_left,h3⟩,h4⟩,h5⟩
    · intro s hs t ht hne
      rcases mem_insert.mp hs with es|hs₁ <;> rcases mem_insert.mp ht with et|ht₁
      · exact (hne (es.trans et.symm)).elim
      · rw [es];exact (hx _ ht₁).symm
      · rw [et];exact hx _ hs₁
      · rw [he s hs₁,he t ht₁];exact hd s hs₁ t ht₁ hne

theorem limit {i v w : ℕ} {E : Finset ℕ}
    (hE : ∀ x, R.ready i B.k E x → ¬ S.stop b B.t d x)
    (hv : S.reach b B.t d v) (hw : w.divisors.card ≤ 2^d)
    (h : R.ready i B.k E (v*w)) :
    contribution f (S.a*(v*w)) < (b:ℤ)^(6*d) := by
  apply lt_of_not_ge
  exact fun hx => hE _ h ⟨(count_mul v w).trans (by rw [pow_add]; exact Nat.mul_le_mul hv.1 hw),hx⟩

end Supply
end LambertVariation.Regime
