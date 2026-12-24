module

public import RareRepeats.SparseLambert.Kernel

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem rare (d c K : ℕ) (hd : 0 < d) : (small d c K).card ≤ K := by
  let g := d.gcd c
  let q := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c hd
  have hgd : g ∣ d := Nat.gcd_dvd_left ..
  have hq : g*q = d := Nat.mul_div_cancel' hgd
  have hq' : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have h (s : ℕ) (hs : s ∈ small d c K) :
      s/q < g ∧ g ≤ c*s%d ∧ c*s%d ≤ K ∧ g ∣ c*s%d := by
    obtain ⟨hs,hp,hk⟩ := mem_filter.mp hs
    have h₁ : g ∣ c*s%d := (Nat.dvd_mod_iff hgd).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) s)
    exact ⟨(Nat.div_lt_iff_lt_mul hq').mpr (by rw [hq]; exact mem_range.mp hs),
      Nat.le_of_dvd hp h₁,hk,h₁⟩
  let f := fun s => c*s%d - g + s/q
  suffices (small d c K).card ≤ (range K).card by simpa
  apply card_le_card_of_injOn f
  · intro s hs
    obtain ⟨a,b,e,_⟩ := h s hs
    apply mem_range.mpr; unfold f; omega
  · intro s hs t ht e
    obtain ⟨a,b,_,r⟩ := h s hs
    obtain ⟨a',b',_,r'⟩ := h t ht
    unfold f at e
    have eq : c*s%d + s/q = c*t%d + t/q := by omega
    have eq' := congrArg (fun x => x%g) eq
    simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd r, Nat.mod_eq_zero_of_dvd r',
      zero_add, Nat.mod_mod] at eq'
    rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt a'] at eq'
    have he : c*s ≡ c*t [MOD d] := by unfold Nat.ModEq; omega
    have he' : s%q = t%q := he.cancel_left_div_gcd hd
    calc
      _ = s%q + q*(s/q) := (Nat.mod_add_div s q).symm
      _ = t := by rw [he',eq',Nat.mod_add_div]

theorem many (d : ℕ) : d ≤ d.totient * 2^d.primeFactors.card := by
  let P := d.primeFactors
  have hp (p) (h : p ∈ P) := (Nat.prime_of_mem_primeFactors h).two_le
  have hpos : 0 < ∏ p ∈ P, (p-1) := prod_pos (fun p h => by have := hp p h; omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [mul_assoc, show d*(∏ p ∈ P, (p-1)) = _ from (Nat.totient_mul_prod_primeFactors d).symm]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ p ∈ P, 2 * (p-1) := by
      exact prod_le_prod fun p h => by have := hp p h; omega
    _ = _ := by simp [P, prod_mul_distrib]

end SparseLambert
