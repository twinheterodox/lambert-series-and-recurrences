module
public import Patterns.Switch

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
open E257.CRT
variable {p d k D j R n e v : ℕ}

def den (p v : ℕ) := if v = 0 ∧ p = 2 then 3 else p^v + 1

theorem den_spec (hp : p.Prime) (v : ℕ) :
    Nat.Coprime p (den p v) ∧ p^v < den p v ∧ den p v ≤ p^v+2 := by
  unfold den
  split
  · rename_i h
    rw [h.1,h.2]
    decide
  · refine ⟨?_,by omega,by omega⟩
    by_cases hv : v = 0
    · subst v
      rw [pow_zero]
      apply (Nat.coprime_primes hp Nat.prime_two).mpr
      tauto
    · rw [hp.coprime_iff_not_dvd]
      intro h
      have := (Nat.dvd_add_right (dvd_pow_self p hv)).mp h
      exact hp.not_dvd_one this

def Fits (p D n k v : ℕ) := den p v * (n+k) ≡ p^v [MOD p^D]

theorem Fits.center (h : Fits p D n k v) (hp : p.Prime) (hv : v ≤ D) :
    Nat.gcd (n+k) (p^D) = p^v :=
  (((den_spec hp v).1.symm.pow_right D).gcd_mul_left_cancel _).symm.trans
    (Nat.ModEq.gcd_eq h |>.trans (Nat.gcd_eq_left (pow_dvd_pow _ hv)))

theorem Fits.unique {n' : ℕ} (h : Fits p D n k v) (h' : Fits p D n' k v)
    (hp : p.Prime) (j : ℕ) : Nat.gcd (n+j) (p^D) = Nat.gcd (n'+j) (p^D) := by
  have he : den p v * (n+k) ≡ den p v * (n'+k) [MOD p^D] := Nat.ModEq.trans h (Nat.ModEq.symm h')
  have h1 : den p v * (n+j) ≡ den p v * (n'+j) [MOD p^D] := by
    simp only [mul_add] at he ⊢
    exact (Nat.ModEq.add_right_cancel' _ he).add_right _
  have hc := (den_spec hp v).1.symm.pow_right D
  rw [← hc.gcd_mul_left_cancel (n+j),← hc.gcd_mul_left_cancel (n'+j)]
  exact h1.gcd_eq

theorem large_off (h : p^v ∣ n+k) (hp : p.Prime) (hv : v ≤ D)
    (hjk : j ≠ k) (h1 : j < p^v) (h2 : k < p^v) :
    Nat.gcd (n+j) (p^D) = Nat.gcd (n+j) (p^v) := by
  refine Nat.dvd_antisymm ?_ (Nat.gcd_dvd_gcd_of_dvd_right _ (pow_dvd_pow p hv))
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (n+j) (p^D))
  rw [hr]
  apply pow_dvd_pow
  by_contra! hlt
  have ha : p^v ∣ n+j :=
    (pow_dvd_pow p hlt.le).trans (hr ▸ Nat.gcd_dvd_left _ _)
  have he : n+j ≡ n+k [MOD p^v] :=
    (Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr h).symm
  have hb : j ≡ k [MOD p^v] := Nat.ModEq.add_left_cancel' _ he
  exact hjk (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using hb)

theorem compare_large {n' w : ℕ} (h : Fits p D n k v) (h' : Fits p D n' k w)
    (hp : p.Prime) (hv : v ≤ D) (hw : w ≤ D) (hwv : w ≤ v)
    (hjk : j ≠ k) (h1 : j < p^w) (h2 : k < p^w) :
    Nat.gcd (n+j) (p^D) = Nat.gcd (n'+j) (p^D) := by
  have h3 : p^w ∣ n+k := (pow_dvd_pow _ hwv).trans
    (by rw [← h.center hp hv]; exact Nat.gcd_dvd_left _ _)
  have h4 : p^w ∣ n'+k := by rw [← h'.center hp hw]; exact Nat.gcd_dvd_left _ _
  rw [large_off h3 hp hw hjk h1 h2,large_off h4 hp hw hjk h1 h2]
  have hh : n+k ≡ n'+k [MOD p^w] :=
    (Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr h4).symm
  exact ((Nat.ModEq.add_right_cancel' k hh).add_right j).gcd_eq

theorem Fits.absent (h : Fits p D n k 0) (hp : p.Prime) (hD : 0 < D)
    (h1 : 2*j+1 < p) (h2 : 2*k+2 < p) : Nat.gcd (n+j) (p^D) = 1 := by
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [hp.coprime_iff_not_dvd]
  intro hno
  have hh : 2*(n+k) ≡ 1 [MOD p] := by
    simpa [den,show p ≠ 2 by omega] using Nat.ModEq.of_dvd (dvd_pow_self _ hD.ne') h
  have h0 := (Nat.modEq_zero_iff_dvd.mpr hno).mul_left 2
  have he : 2*k ≡ 1+2*j [MOD p] := by
    have e := (h0.add_right (2*k)).symm
    rw [mul_zero,zero_add,show 2*(n+j)+2*k = 2*(n+k)+2*j by ring] at e
    exact e.trans (hh.add_right _)
  have : 2*k = 1+2*j := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 2*k < p),Nat.mod_eq_of_lt (by omega : 1+2*j < p)] using he
  omega

end Switch

end Patterns
