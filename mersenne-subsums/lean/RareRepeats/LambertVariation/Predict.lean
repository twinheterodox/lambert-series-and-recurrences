module

public import RareRepeats.LambertVariation.Boxes

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
def Cover (f : ℕ → ℤ) (K : ℕ) (E : Finset ℕ) :=
  ∃ F : Finset (Finset ℕ), (∀ S ∈ F, S ⊆ E ∧ Good f S) ∧
    F.card ≤ K ∧ (E \ F.biUnion id).card ≤ K

def problem (f : ℕ → ℤ) (E : Finset ℕ) (m j : ℕ) (c t : ℝ) (n : ℕ) :=
  ∃ S ∈ E.powerset, ¬Good f S ∧ affected f S (fun _ => m) j c t n

variable {E : Finset ℕ} {f : ℕ → ℤ} {m j n w h K : ℕ} {c t : ℝ}

theorem cheap (he : primes E) (hc : 0 < c) (hj : 0 < j)
    (hr : ∀ S ⊆ E, ¬Good f S → primes S → Rare f S (fun _ => m)) :
    Thin (problem f E m j c) := by
  have hs (S) (hs : S ∈ E.powerset) :
      Thin (fun t n => ¬Good f S ∧ affected f S (fun _ => m) j c t n) := by
    by_cases h : Good f S
    · simpa [h] using Thin.empty
    have hx := mem_powerset.mp hs
    exact ((hr S hx h (he.subset hx)).scarce hc hj).mono (Eventually.of_forall fun _ _ _ h => h.2)
  exact Thin.any hs

theorem force (hf : ∀ v, f v = 0 ∨ f v = 1) (he : primes E) (hm : 0 < m)
    (hj : j ≤ K) (hE : ¬Cover f K E) (hp : ¬problem f E m j c t n)
    {x : ℕ} (hd : x*block E m ∣ n+j) (hu : exp (c*t) ≤ x) :
    (2:ℤ)^j ∣ ∑ d ∈ (block E m).divisors, f (x*d) := by
  by_contra h
  obtain ⟨u,hx,hb,ho⟩ := slice hm he h
  let g (T : Finset ℕ) := f (u * side T (fun _ => m))
  obtain ⟨F,hF,_,hs⟩ := covered (g:=g) (E:=E) (fun _ => hf _) ho
  have hu' : 0 < u := Nat.pos_of_dvd_of_pos hb
    (Nat.mul_pos (show 0 < x by exact_mod_cast (exp_pos _).trans_le hu) (he.pos _))
  apply hE
  refine ⟨F,?_,by omega,by omega⟩
  intro S hS
  obtain ⟨h1,h2⟩ := mem_filter.mp (hF hS)
  exact ⟨mem_powerset.mp h1,by
    by_contra hn
    exact hp ⟨S,h1,hn,u,hu.trans (Nat.cast_le.mpr (Nat.le_of_dvd hu' hx)),hb.trans hd,h2⟩⟩

theorem predict (hf : ∀ v, f v = 0 ∨ f v = 1) (he : primes E) (hm : 0 < m)
    (hj : j ≤ K) (hE : ¬Cover f K E) (hp : ¬problem f E m j c t n)
    (hw : 0 < w) (hu : ∀ p : ℕ, Nat.Prime p → p ∣ w → c*t < log p)
    (ha : h.Coprime (block E m)) (hb : w.Coprime (h*block E m))
    (hy : n+j = w*(h*block E m)) :
    contribution f (h*block E m) ≡ contribution f (n+j) [ZMOD (2:ℤ)^j] := by
  rw [Int.modEq_iff_dvd,hy,contribution,contribution,divisor_sum hb,
    ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr hw.ne')]
  simp only [one_mul,add_sub_cancel_left]
  refine dvd_sum ?_
  intro v hv
  obtain ⟨hne,hv'⟩ := mem_erase.mp hv
  obtain ⟨hdiv,_⟩ := Nat.mem_divisors.mp hv'
  have hv0 := Nat.pos_of_dvd_of_pos hdiv hw
  have hq := Nat.minFac_prime hne
  have hq' := Nat.minFac_dvd v
  have hs := (lt_log_iff_exp_lt (by exact_mod_cast hq.pos)).mp (hu _ hq (hq'.trans hdiv))
  rw [divisor_sum ha]
  apply dvd_sum
  intro d hd
  obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp hd
  simp_rw [← mul_assoc v d]
  refine force hf he hm hj hE hp ?_ ?_
  · rw [hy,mul_assoc]
    exact Nat.mul_dvd_mul hdiv (Nat.mul_dvd_mul h1 (dvd_refl _))
  exact hs.le.trans (Nat.cast_le.mpr ((Nat.le_of_dvd hv0 hq').trans (Nat.le_mul_of_pos_right _
    (Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero h2)))))

end LambertVariation.Cube
