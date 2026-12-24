module

public import RareRepeats.LambertVariation.Unitary

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {E : Finset ℕ} {f : ℕ → ℤ}
def err (i : ℕ) : ℝ := 1/((i:ℝ)+1)

theorem pick (hg : Good f E) (i : ℕ) :
    ∃ z : ℝ, i ≤ z ∧ ∀ S ⊆ E, S.Nonempty → ∀ r : ℕ → ℕ,
      (∀ p ∈ S, r p ∣ Nat.factorial i) → primes E →
      exp ((1-2*err i)*z) ≤ ((wins f S r z).card:ℝ) := by
  rcases hg with h|h
  · subst E
    exact ⟨i,le_rfl,fun _ hs hn => (hn.ne_empty (by simpa using hs)).elim⟩
  let m : ℕ → ℕ := fun _ => Nat.factorial i
  have h0 : 0 < err i := by unfold err; positivity
  have h1 : ¬ ∀ᶠ z : ℝ in atTop, ((wins f E m z).card:ℝ) ≤ exp ((1-err i)*z) :=
    fun hh => h _ (Nat.factorial_pos i) ⟨err i,h0,hh⟩
  have h2 : ∃ z : ℝ, i ≤ z ∧ side E m ≤ exp (err i*z) ∧
      exp ((1-err i)*z) < ((wins f E m z).card:ℝ) := by
    by_contra! hx
    apply h1
    filter_upwards [shrink h0 (side E m),eventually_ge_atTop (i:ℝ)] with z ht hi
    exact hx z hi ht
  obtain ⟨z,hi,hs,hw⟩ := h2
  refine ⟨z,hi,?_⟩
  intro S hS _ r hr he
  apply le_of_mul_le_mul_left _ (exp_pos (err i*z))
  rw [← exp_add,show err i*z+(1-2*err i)*z=(1-err i)*z by ring]
  have hu := count (f:=f) (z:=z) (r:=m) he hS hr
  exact hw.le.trans (le_trans (by exact_mod_cast hu :
    ((wins f E m z).card:ℝ) ≤ side E m * ((wins f S r z).card:ℝ))
    (mul_le_mul_of_nonneg_right hs (by positivity)))

def successful (f : ℕ → ℤ) (Q : ℕ) (Y : ℝ) :=
  (Icc 1 ⌊Y⌋₊).filter (fun n => n*Q ≤ ⌊Y⌋₊ ∧
    ¬(2:ℤ) ∣ ∑ d ∈ Q.divisors.filter (fun d => d.Coprime (Q/d)), f (n*d))

theorem win (f : ℕ → ℤ) {Q : ℕ} (hq : Q ≠ 0) (z : ℝ) :
    wins f Q.primeFactors Q.factorization z = successful f Q (exp z) := by
  have he : side Q.primeFactors Q.factorization = Q :=
    (Nat.prod_primeFactors_pow_factorization hq).symm
  simp only [wins,successful,he,translate hq]

theorem calendar {P : ℕ → Prop} (hp : ∀ p, P p → Nat.Prime p)
    (h : ∀ E, (∀ p ∈ E, P p) → Good f E) :
    ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧
      ∀ Q : ℕ, 1 < Q → (∀ p ∈ Q.primeFactors, P p) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, Y i ^ (1-ε) ≤ ((successful f Q (Y i)).card:ℝ) := by
  let E (i : ℕ) := (range i).filter P
  have he (i : ℕ) : primes (E i) := fun p h => hp p (mem_filter.mp h).2
  choose z hz hu using fun i => pick (h (E i) (fun _ hh => (mem_filter.mp hh).2)) i
  have ht : Tendsto z atTop atTop := tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  refine ⟨fun i => exp (z i),tendsto_exp_atTop.comp ht,?_⟩
  intro Q hQ hP ε hε
  have hn : Q.primeFactors.Nonempty := nonempty_iff_ne_empty.mpr (by
    rw [Ne,Nat.primeFactors_eq_empty]; omega)
  have he' : ∀ᶠ i in atTop, 2*err i ≤ ε := by
    have ht' : Tendsto err atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht'.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with i hi
    linarith
  have primes' := (eventually_all_finset Q.primeFactors).mpr (fun p _ =>
    (eventually_gt_atTop p).and (eventually_ge_atTop (Q.factorization p)))
  filter_upwards [he',primes'] with i hi hj
  rw [← win _ (by omega : Q ≠ 0),← exp_mul]
  have hs : Q.primeFactors ⊆ E i :=
    fun p h' => mem_filter.mpr ⟨mem_range.mpr (hj p h').1,hP p h'⟩
  refine le_trans ?_ (hu i _ hs hn Q.factorization (fun p h' =>
    Nat.dvd_factorial (exponents Q p h') (hj p h').2) (he i))
  rw [mul_comm,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) ((Nat.cast_nonneg _).trans (hz i))

end LambertVariation.Cube

namespace LambertVariation.Cube
open Filter

theorem coloring {f : ℕ → ℤ} (A : Sequence 2 f) (hf : ∀ n, f n = 0 ∨ f n = 1) :
    ∃ K L : ℕ, ∃ g : ℕ → ℕ, (∀ p, g p ≤ K) ∧
      ∀ k ≤ K, ∃ Y : ℕ → ℝ, Tendsto Y atTop atTop ∧
      ∀ Q : ℕ, 1 < Q → (∀ p ∈ Q.primeFactors, L < p ∧ g p = k) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, Y i ^ (1-ε) ≤ ((successful f Q (Y i)).card:ℝ) := by
  obtain ⟨K,L,g,hg,h⟩ := partition A hf
  refine ⟨K,L,g,hg,fun k _ => ?_⟩
  let P (p : ℕ) := Nat.Prime p ∧ L < p ∧ g p = k
  obtain ⟨Y,ht,hu⟩ := calendar (f:=f) (P:=P) (fun _ hp => hp.1)
    (fun E he => h E (fun p hp => (he p hp).1) (fun p hp => (he p hp).2.1)
      k (fun p hp => (he p hp).2.2))
  exact ⟨Y,ht,fun Q hq hp => hu Q hq (fun p h' => ⟨Nat.prime_of_mem_primeFactors h',hp p h'⟩)⟩

end LambertVariation.Cube
