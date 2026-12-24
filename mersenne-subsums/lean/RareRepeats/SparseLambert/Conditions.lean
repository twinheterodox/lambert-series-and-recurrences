module

public import RareRepeats.SparseLambert.Choices

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem fit_down {M n : ℕ} {C : ℕ → ℕ} (h : Fits M C n) {e : ℕ} (he : e ∣ M) :
    Fits e C n := fun p k hp hk => h p k hp (hk.trans he)

theorem fit_eq {M n n' : ℕ} {C : ℕ → ℕ} (h : Fits M C n) (he : n' ≡ n [MOD M]) :
    Fits M C n' := fun p k hp hk => (he.of_dvd hk).trans (h p k hp hk)

theorem composite {e n t : ℕ}
    (h : ∀ p k : ℕ, p.Prime → p^k ∣ e → n ≡ t [MOD p^k]) : n ≡ t [MOD e] := by
  rcases le_total n t with l|l
  · rw [Nat.modEq_iff_dvd' l, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hd => (h p k hp hd).dvd'
  · symm
    rw [Nat.modEq_iff_dvd' l, Nat.dvd_iff_prime_pow_dvd_dvd]
    exact fun p k hp hd => (h p k hp hd).symm.dvd'

theorem simultaneous (M : ℕ) (hM : 0 < M) (C : ℕ → ℕ) :
    ∃ x < M, Fits M C x := by
  let S := fun p => p^M.factorization p
  have h₁ : ∀ p ∈ M.primeFactors, S p ≠ 0 :=
    fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h₂ : (↑M.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime S) :=
    fun _ hp _ hq h => Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) h
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset C S M.primeFactors h₁ h₂
  refine ⟨x%M,Nat.mod_lt _ hM,fit_eq (n := x) ?_ (Nat.mod_modEq _ _)⟩
  intro p k hp hk
  by_cases he : k = 0
  · simp [he,Nat.ModEq,Nat.mod_one]
  have h : p ∈ M.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ he).trans hk,hM.ne'⟩
  exact (hx p h).of_dvd (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hM.ne').mp hk))

theorem constraint {e n : ℕ} {C : ℕ → ℕ} (h : Fits e C n) (u : ℕ) (hu : e ∣ n+u)
    (B : Finset ℕ) (hc : ∀ p, C p ∈ B) : e ∣ ∏ c ∈ B, (c+u) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  have he := ((h p k hp hk).add_right u).dvd_iff (dvd_refl _)
  exact (he.mp (hk.trans hu)).trans (dvd_prod_of_mem (fun c => c+u) (hc p))

theorem volume {e n t d s : ℕ} {I : Finset ℕ} (h : Fits e (corner t d s I) n)
    (ht : t ≤ d) (hi : I ⊆ d.primeFactors) (u : ℕ) (hu : 0 < u) (he : e ∣ n+u) :
    e ≤ (2*d+u)^(d.primeFactors.card+1) := by
  let B := insert t (I.image (fun p => t + d/p*(s%p)))
  have hb : B.card ≤ d.primeFactors.card+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_le_card hi)) _)
  have hc : ∀ p, corner t d s I p ∈ B := by
    intro p; by_cases hp : p ∈ I
    · exact mem_insert_of_mem (mem_image.mpr ⟨p,hp,by simp [corner,hp]⟩)
    · simp [B,corner,hp]
  calc
    e ≤ ∏ c ∈ B, (c+u) :=
      Nat.le_of_dvd (prod_pos fun _ _ => by omega) (constraint h u he B hc)
    _ ≤ ∏ _c ∈ B, (2*d+u) := by
      apply prod_le_prod
      intro c hc'
      rcases mem_insert.mp hc' with rfl|h'
      · omega
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
      have hv := Nat.dvd_of_mem_primeFactors (hi hp)
      have hx := Nat.mul_le_mul_left (d/p) (Nat.mod_lt s (Nat.prime_of_mem_primeFactors (hi hp)).pos).le
      rw [Nat.div_mul_cancel hv] at hx; omega
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) hb

end SparseLambert
