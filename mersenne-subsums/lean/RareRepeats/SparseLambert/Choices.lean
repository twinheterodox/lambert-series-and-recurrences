module

public import RareRepeats.SparseLambert.Counting

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem avoid (d K : ℕ) (hd : 0 < d)
    (hs : 2^d.primeFactors.card * (K+K) * 2^d.primeFactors.card < d) :
    ∃ s : ℕ, s < d ∧ d.Coprime s ∧ ∀ I ⊆ d.primeFactors, s ∉ bad d (code d I) K := by
  let P := d.primeFactors
  let T := P.powerset.biUnion (fun I => bad d (code d I) K)
  have h : T.card ≤ 2^P.card * (K+K) := by
    calc
      T.card ≤ ∑ I ∈ P.powerset, (bad d (code d I) K).card := card_biUnion_le
      _ ≤ ∑ _I ∈ P.powerset, (K+K) := by
        apply sum_le_sum; intro I _
        exact (card_union_le ..).trans (Nat.add_le_add (rare d _ _ hd) (rare d _ _ hd))
      _ = _ := by rw [sum_const, smul_eq_mul, card_powerset]
  have lt : T.card < d.totient :=
    h.trans_lt (Nat.lt_of_mul_lt_mul_right (hs.trans_le (many d)))
  by_contra! hn
  apply lt.not_ge
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card; intro s hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  obtain ⟨I,hi,he⟩ := hn s (mem_range.mp ha) hb
  exact mem_biUnion.mpr ⟨I,mem_powerset.mpr hi,he⟩

theorem distant (d c K s h u : ℕ) (hd : 0 < d) (hs : s < d)
    (hb : s ∉ bad d c K) (hc : ¬ d ∣ c*s) (hh : h ≤ K)
    (he : u+c*s ≡ h [MOD d]) : K < u := by
  by_contra! hu
  have hx : s ∈ range d := mem_range.mpr hs
  have hne : u ≠ h := by
    intro e; subst u
    exact hc (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel
      (Nat.ModEq.refl h) (by simpa using he : h + c*s ≡ h+0 [MOD d])))
  have hk : K < d := by
    by_contra! he'
    exact hb (mem_union_left _ (mem_filter.mpr ⟨hx,
      Nat.pos_of_ne_zero fun h₀ => hc (Nat.dvd_of_mod_eq_zero h₀), (Nat.mod_lt _ hd).le.trans he'⟩))
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hm : c*s ≡ h-u [MOD d] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl u)
      (by rw [Nat.add_sub_of_le hlt.le];exact he)
    have hv : c*s%d = h-u := by
      change c*s%d = (h-u)%d at hm
      rwa [Nat.mod_eq_of_lt (by omega : h-u<d)] at hm
    apply hb; apply mem_union_left
    exact mem_filter.mpr ⟨hx, by omega, by omega⟩
  · have hz : (d-c%d)*s + c*s ≡ 0 [MOD d] := by
      have h₁ : d-c%d+c ≡ 0 [MOD d] := by
        calc
          _ ≡ d-c%d+c%d [MOD d] := (Nat.ModEq.refl _).add (Nat.mod_modEq c d).symm
          _ ≡ 0 [MOD d] := by rw [Nat.sub_add_cancel (Nat.mod_lt c hd).le]; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
      simpa only [add_mul, zero_mul] using h₁.mul_right s
    have hm : (d-c%d)*s ≡ u-h [MOD d] := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (c*s))
      apply hz.trans
      symm
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl h)
      rw [← add_assoc, Nat.add_sub_of_le hlt.le, add_zero]
      exact he
    have hv : (d-c%d)*s%d = u-h := by
      change (d-c%d)*s%d = (u-h)%d at hm
      rwa [Nat.mod_eq_of_lt (by omega : u-h<d)] at hm
    apply hb; apply mem_union_right
    exact mem_filter.mpr ⟨hx, by omega, by omega⟩

end SparseLambert
