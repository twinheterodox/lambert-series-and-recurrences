module

public import RareRepeats.SparseLambert.Separation

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem toggled (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (f : Finset ℕ → ℝ)
    (hf : ∀ I ⊆ P, p ∉ I → f (insert p I) = f I) :
    ∑ I ∈ P.powerset, (sign I : ℝ) * f I = 0 := by
  let R := (P.erase p).powerset
  have absent : ∀ I ∈ R, p ∉ I :=
    fun I hi h => notMem_erase _ _ (mem_powerset.mp hi h)
  have hdis : Disjoint R (R.image (insert p)) := by
    rw [disjoint_left]
    intro I hi h
    obtain ⟨J,_,rfl⟩ := mem_image.mp h
    exact absent _ hi (mem_insert_self ..)
  have hinj : Set.InjOn (insert p) (R : Set (Finset ℕ)) := by
    intro I hi J hj h
    simpa [absent I hi,absent J hj] using congrArg (fun F : Finset ℕ => F.erase p) h
  rw [← insert_erase hp,powerset_insert,sum_union hdis,sum_image hinj,← sum_add_distrib]
  apply sum_eq_zero
  intro I hi
  have hh := absent I hi
  rw [hf I ((mem_powerset.mp hi).trans (erase_subset ..)) hh,sign,sign,
    card_insert_of_notMem hh,pow_succ]
  push_cast
  ring

theorem cancel (b d s t e : ℕ) (a : ℕ → ℤ) (N : Finset ℕ → ℕ)
    (hd : 0 < d) (he : ¬d ∣ e)
    (hn : ∀ I ⊆ d.primeFactors, Fits e (corner t d s I) (N I)) :
    ∑ I ∈ d.primeFactors.powerset, (sign I : ℝ) * term b a (N I) e = 0 := by
  have he' : e ≠ 0 := fun h => he (by simp [h])
  rw [← Nat.factorization_prime_le_iff_dvd hd.ne' he'] at he
  push Not at he
  obtain ⟨p,hp,hlt⟩ := he
  have pd : p ∣ d := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hlt
    omega
  have ph := Nat.mem_primeFactors.mpr ⟨hp,pd,hd.ne'⟩
  apply toggled _ p ph
  intro I hi _
  have heq : N (insert p I) ≡ N I [MOD e] := by
    apply composite
    intro q k hq hk
    apply (hn _ (insert_subset ph hi) q k hq hk).trans
    apply Nat.ModEq.trans _ (hn I hi q k hq hk).symm
    by_cases h : q = p
    · subst q
      have l := (hp.pow_dvd_iff_le_factorization he').mp hk
      have h₁ : p^k ∣ d/p := Nat.dvd_div_of_mul_dvd (by
        rw [← pow_succ']; exact (hp.pow_dvd_iff_le_factorization hd.ne').mpr (by omega))
      unfold corner
      apply Nat.ModEq.add_left
      split_ifs <;> first | exact Nat.ModEq.refl _ | exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h₁ _)
    · simp [corner,h,Nat.ModEq]
  unfold term kernel
  rw [show N (insert p I) % e = N I % e from heq]

end SparseLambert
