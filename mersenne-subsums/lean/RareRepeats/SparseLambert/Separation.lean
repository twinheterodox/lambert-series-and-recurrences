module

public import RareRepeats.SparseLambert.Conditions

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem other (d p k : ℕ) (I : Finset ℕ) (hi : I ⊆ d.primeFactors)
    (hp : p.Prime) (hk : p^k ∣ d) (hne : p ∉ I) : p^k ∣ code d I := by
  apply dvd_sum
  intro q hq
  have ht := Nat.prime_of_mem_primeFactors (hi hq)
  apply (((Nat.coprime_primes hp ht).mpr (by rintro rfl; contradiction)).pow_left k).dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (hi hq))]

theorem code_ne (d s : ℕ) (I : Finset ℕ) (hd : 0 < d) (hs : d.Coprime s)
    (hi : I ⊆ d.primeFactors) (hne : I.Nonempty) : ¬d ∣ code d I*s := by
  intro h
  obtain ⟨p,hp⟩ := hne
  have pp := Nat.prime_of_mem_primeFactors (hi hp)
  have pd := Nat.dvd_of_mem_primeFactors (hi hp)
  have hh := (Nat.ordProj_dvd d p).trans (hs.dvd_of_dvd_mul_right h)
  have ht := other d p _ (I.erase p) ((erase_subset p I).trans hi) pp
    (Nat.ordProj_dvd d p) (notMem_erase p I)
  unfold code at hh ht
  rw [← add_sum_erase I _ hp, Nat.dvd_add_left ht] at hh
  have he : p^(d.factorization p+1) ∣ d := by
    rw [pow_succ']
    have h₁ := mul_dvd_mul (dvd_refl p) hh
    rwa [Nat.mul_div_cancel' pd] at h₁
  have := (pp.pow_dvd_iff_le_factorization hd.ne').mp he
  omega

theorem corner_code (d s t n : ℕ) (I : Finset ℕ) (hi : I ⊆ d.primeFactors)
    (hn : Fits d (corner t d s I) n) : n ≡ t + code d I*s [MOD d] := by
  refine composite fun p k hp hk => (hn p k hp hk).trans ?_
  unfold corner
  apply Nat.ModEq.add_left
  by_cases h : p ∈ I
  · have h₁ := (Nat.mod_modEq s p).mul_left' (d/p)
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hi h))] at h₁
    have h₂ := other d p k (I.erase p) ((erase_subset p I).trans hi) hp hk (notMem_erase p I)
    have h₃ := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₂ s)).symm
    rw [ite_eq_left h, code, ← add_sum_erase I _ h, add_mul]
    simpa only [add_zero,code] using (h₁.of_dvd hk).add h₃
  · rw [ite_eq_right h]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (other d p k I hi hp hk h) s)).symm

theorem gap (d K s h e n : ℕ) (I : Finset ℕ) (hd : 0 < d) (hh : h ≤ K)
    (hl : h ≤ d) (he' : 0 < e) (he : d ∣ e) (hs : s < d) (hc : d.Coprime s)
    (hi : I ⊆ d.primeFactors) (hne : I.Nonempty) (hb : s ∉ bad d (code d I) K)
    (hn : Fits e (corner (d-h) d s I) n) : K < e-n%e := by
  have hz : e ∣ n + (e-n%e) := by
    have hint : n%e ≤ e := (Nat.mod_lt n he').le
    have := (Nat.mod_modEq n e).symm.add_right (e-n%e)
    rw [Nat.add_sub_of_le hint] at this
    exact (this.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hh' := (corner_code d s (d-h) n I hi (fit_down hn he)).add_right (e-n%e)
  have h' := hh'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (he.trans hz))
  apply distant d _ K s h _ hd hs hb (code_ne d s I hd hc hi hne) hh
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (d-h))
  rw [add_comm (e-n%e), ← add_assoc, Nat.sub_add_cancel hl]
  exact h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm

end SparseLambert
