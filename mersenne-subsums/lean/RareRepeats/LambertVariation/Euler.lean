module

public import RareRepeats.LambertVariation.Incidence
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {D S : Finset ℕ} {p d : ℕ}

/-- Sum over an injective subfamily. -/
theorem pack {α β : Type} {I : Finset α} {J : Finset β} {f : α → ℝ} {g : β → ℝ}
    (u : α → β) (hu : ∀ i ∈ I, u i ∈ J) (hi : Set.InjOn u ↑I)
    (hf : ∀ i ∈ I, f i ≤ g (u i)) (hg : ∀ i ∈ J, 0 ≤ g i) :
    ∑ i ∈ I, f i ≤ ∑ j ∈ J, g j := by
  refine (sum_le_sum hf).trans ?_
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hu) fun _ h _ => hg _ h

structure Closed (D : Finset ℕ) : Prop where
  pos : ∀ d ∈ D, 0 < d
  div : ∀ d ∈ D, ∀ c, c ∣ d → c ∈ D

def harmonic (D : Finset ℕ) : ℝ := ∑ d ∈ D, 1/(d:ℝ)
def short (N : ℕ) (S : Finset ℕ) :=
  (Icc 1 N).filter fun d => d.primeFactors ⊆ S

theorem closed_short (N : ℕ) (S : Finset ℕ) : Closed (short N S) := by
  refine ⟨fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1,?_⟩
  intro d hd c hc
  obtain ⟨hh,ht⟩ := mem_filter.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hc h1,(Nat.le_of_dvd h1 hc).trans h2⟩,
    (Nat.primeFactors_mono hc (by omega)).trans ht⟩

theorem Closed.multiples (h : Closed D) (p : ℕ) :
    harmonic (D.filter fun d => p ∣ d) ≤ (1/(p:ℝ))*harmonic D := by
  unfold harmonic
  rw [mul_sum]
  apply pack (fun n => n/p)
  · intro n hn
    obtain ⟨ht,hu⟩ := mem_filter.mp hn
    exact h.div n ht _ (Nat.div_dvd_of_dvd hu)
  · intro i hi j hj he
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
      ((congrArg (· * p) he).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
  · intro n hn
    have he : (p:ℝ) * ↑(n/p:ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hn).2
    rw [one_div,one_div,one_div,← mul_inv,he]
  · intro _ _;positivity

theorem Closed.step (h : Closed D) (hp : Nat.Prime p) :
    harmonic D ≤ exp (2*(1/(p:ℝ))) * harmonic (D.filter fun d => ¬ p ∣ d) := by
  set E := D.filter fun d => ¬p ∣ d
  have h₁ : harmonic (D.filter fun d => p ∣ d) + harmonic E = harmonic D :=
    sum_filter_add_sum_filter_not _ _ _
  have h₂ := h.multiples p
  have h₃ : 0 ≤ harmonic D := sum_nonneg fun _ _ => by positivity
  have h₄ : 0 ≤ harmonic E := sum_nonneg fun _ _ => by positivity
  have hx : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hp.two_le)
  have hy : 0 ≤ 1/(p:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h₄)
  nlinarith [mul_le_mul_of_nonneg_right hx h₃,
    mul_le_mul_of_nonneg_left (show harmonic D ≤ 2*harmonic E by
      linarith [mul_le_mul_of_nonneg_right hx h₃]) hy]

theorem Closed.harmonic_le (h : Closed D) (hs : ∀ p ∈ S, Nat.Prime p)
    (hf : ∀ d ∈ D, d.primeFactors ⊆ S) : harmonic D ≤ exp (2*harmonic S) := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    have he : D ⊆ {1} := by
      intro d hd
      by_contra hn
      have ht := h.pos d hd
      have hi : d ≠ 1 := by simpa using hn
      exact notMem_empty _ (hf d hd (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime hi,Nat.minFac_dvd _,ht.ne'⟩))
    have : harmonic D ≤ harmonic {1} :=
      sum_le_sum_of_subset_of_nonneg he fun _ _ _ => by positivity
    simpa [harmonic] using this
  | @insert p S hp ih =>
    let E := D.filter fun d => ¬ p ∣ d
    have he : Closed E := by
      refine ⟨fun _ hd => h.pos _ (mem_filter.mp hd).1,?_⟩
      intro d hd c hc
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨h.div _ h1 _ hc,fun x => h2 (dvd_trans x hc)⟩
    have hh := ih he (fun q hq => hs _ (mem_insert_of_mem hq)) (by
      intro d hd r hr
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      exact (mem_insert.mp (hf d h1 hr)).resolve_left
        (fun x => h2 (x ▸ (Nat.mem_primeFactors.mp hr).2.1)))
    refine (h.step (hs _ (mem_insert_self ..))).trans ?_
    rw [show harmonic (insert p S) = 1/(p:ℝ) + harmonic S from sum_insert hp,mul_add,exp_add]
    exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

theorem penalty_le (hd : d ≠ 0) : penalty d ≤ d.divisors.card := by
  rw [penalty,Nat.card_divisors hd,← prod_const,Nat.cast_prod]
  apply prod_le_prod₀ (by intros; norm_num)
  intro p hp
  obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hp
  have h4 := h1.factorization_pos_of_dvd h3 h2
  exact_mod_cast (show 2 ≤ d.factorization p+1 by omega)

end LambertVariation.Sieve
