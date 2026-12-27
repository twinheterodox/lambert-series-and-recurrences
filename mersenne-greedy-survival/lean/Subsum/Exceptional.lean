module
public import Subsum.Divisors
public import Subsum.Friable

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m N R h Q p : ℕ} {S : Finset ℕ}

theorem multiples_cap (hp : 0 < p) (hv : S ⊆ Icc 1 Q) (hd : ∀ q ∈ S, p ∣ q) :
    #S ≤ Q / p := by
  have he (q) (hq : q ∈ S) := Nat.div_mul_cancel (hd q hq)
  rw [show Q/p = #(Icc 1 (Q/p)) by simp]
  refine card_le_card_of_injOn (fun q => q/p) (fun q hq => mem_Icc.mpr ⟨?_,
    Nat.div_le_div_right (mem_Icc.mp (hv hq)).2⟩) ?_
  · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp (hv hq)).1 (hd q hq)) hp
  · intro x hx y hy h
    exact (he x hx).symm.trans ((congrArg (· * p) h).trans (he y hy))

theorem Layout.pay (g : Layout D m N R 1 h) :
    R * #(danger m (120*h) N (R^3)) ≤ 2^(m*R^8) := by
  have hh := g.lim₂
  have hr := g.big
  have hv := g.lim₃
  have hd := g.depth
  have hj : R^3+1 ≤ m := by
    have := Nat.pow_lt_pow_right (by omega : 1 < R) (by decide : 3 < 10)
    omega
  refine le_trans (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (danger_size (L:=120*h) (by omega : m ≤ N) hj g.upper)) ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : R ≤ R^3 := le_self_pow₀ (by omega) (by decide)
  have h₂ : 64 ≤ R^5 := le_trans (by omega : 64 ≤ R) (le_self_pow₀ (by omega) (by decide))
  have h₃ := Nat.mul_le_mul_left (m*R^3) h₂
  have h₄ := Nat.le_mul_of_pos_right m (by omega : 0 < R^3)
  rw [show R^8 = R^3*R^5 by ring,← mul_assoc]
  linarith

def faults (Q D m N R h : ℕ) :=
  (Icc 1 Q).filter (fun q => q < 2^D ∨ ¬Clean m (120*h) N (R^3) q)

theorem fault_cost (g : Layout D m N R 1 h) (hq : 2^(2*D) ≤ Q) :
    R * #(faults Q D m N R h) ≤ 6*Q := by
  let A := m*R^8
  let Y := 2^A
  let U := (Icc 1 Q).filter (fun q => 2^D ≤ q ∧ ∀ p ∈ q.primeFactors, p ≤ Y)
  let P := danger m (120*h) N (R^3)
  let V := fun p : ℕ => (Icc 1 Q).filter (fun q => Y < p ∧ p ∣ q)
  have hs : faults Q D m N R h ⊆ range (2^D) ∪ U ∪ P.biUnion V := by
    intro q hq
    obtain ⟨hv,ht⟩ := mem_filter.mp hq
    by_cases hb : q < 2^D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_range.mpr hb))))
    by_cases hp : ∀ p ∈ q.primeFactors, p ≤ Y
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hv,le_of_not_gt hb,hp⟩))))
    push Not at hp
    obtain ⟨p,hh,hg⟩ := hp
    have hd := Nat.dvd_of_mem_primeFactors hh
    have hh' : p ∈ P := by
      by_contra hn
      exact ht.resolve_left hb (force_clean (Nat.prime_of_mem_primeFactors hh) hd hn)
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,hh',mem_filter.mpr ⟨hv,hg,hd⟩⟩))
  have hh := g.big
  have hr := g.room
  have hv := g.lim₂
  have hd : R ≤ D := (le_self_pow₀ (by omega) (by decide : (42:ℕ) ≠ 0)).trans hr
  have h₀ : R * #(range (2^D)) ≤ Q := by
    rw [card_range]
    rw [two_mul,pow_add] at hq
    exact (Nat.mul_le_mul_right _ (hd.trans Nat.lt_two_pow_self.le)).trans hq
  have h₁ : R * #U ≤ 4*Q := by
    have ha : A*R ≤ D := by
      unfold A
      rw [mul_assoc,← pow_succ]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))).trans g.high
    apply le_of_mul_le_mul_left _ (by unfold A; exact Nat.mul_pos (by omega) (by positivity) : 0 < A)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ ha).trans (smooth_card (filter_subset ..)
      (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2))
  have h₂ : R * #(P.biUnion V) ≤ Q := by
    have hy : 0 < Y := by unfold Y; positivity
    have hk : #(P.biUnion V) ≤ #P * (Q/Y) := by
      refine union_cap _ _ _ fun p _ => ?_
      by_cases hp : Y < p
      · exact (multiples_cap (hy.trans hp) (filter_subset ..)
          (fun _ h => (mem_filter.mp h).2.2)).trans (Nat.div_le_div_left hp.le hy)
      · simp [V,hp]
    refine (Nat.mul_le_mul_left _ hk).trans ?_
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ g.pay).trans (Nat.mul_div_le _ _)
  have hc := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have ht := Nat.mul_le_mul_left R hc
  rw [mul_add,mul_add] at ht
  omega

end Subsum
