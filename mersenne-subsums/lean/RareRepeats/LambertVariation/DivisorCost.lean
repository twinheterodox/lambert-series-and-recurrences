module

public import RareRepeats.LambertVariation.Euler

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {D S : Finset ℕ} {p d n : ℕ}

theorem Closed.penalty_sum (h : Closed D) (hs : ∀ p ∈ S, Nat.Prime p)
    (hf : ∀ d ∈ D, d.primeFactors ⊆ S) :
    ∑ d ∈ D, penalty d / d ≤ exp (4*harmonic S) := by
  have hw := h.harmonic_le hs hf
  have hn : 0 ≤ harmonic D := sum_nonneg fun _ _ => by positivity
  rw [show 4*harmonic S=2*harmonic S+2*harmonic S by ring,exp_add]
  refine le_trans ?_ (mul_le_mul hw hw hn (exp_pos _).le)
  let I := D.sigma (fun d => d.divisors)
  have he : ∑ d ∈ D, penalty d/d ≤ ∑ z ∈ I, 1/(z.1:ℝ) := by
    rw [Finset.sum_sigma]
    apply sum_le_sum
    intro d hd
    simp only [sum_const,nsmul_eq_mul,mul_one_div]
    exact div_le_div_of_nonneg_right (penalty_le (h.pos d hd).ne') (by positivity)
  refine he.trans ?_
  unfold harmonic
  rw [sum_mul_sum]
  let u (z : Σ _ : ℕ, ℕ) := (z.2,z.1/z.2)
  have hu (z) (hz : z ∈ I) : z.2 ∣ z.1 := (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have ht (z) (hz : z ∈ I) : (u z).1 * (u z).2 = z.1 := Nat.mul_div_cancel' (hu z hz)
  rw [← sum_product']
  apply pack u
  · intro z hz
    have hx := h.div z.1 (mem_sigma.mp hz).1
    exact mem_product.mpr ⟨hx _ (hu z hz),hx _ (Nat.div_dvd_of_dvd (hu z hz))⟩
  · rintro ⟨i,c⟩ hi ⟨j,d⟩ hj he
    have h1 : i = j := (ht _ hi).symm.trans
      ((congrArg (fun z : ℕ × ℕ => z.1 * z.2) he).trans (ht _ hj))
    have h2 : c = d := congrArg Prod.fst he
    rw [h1,h2]
  · intro z hz
    rw [one_div,one_div,one_div,← mul_inv,← Nat.cast_mul,ht z hz]
  · intro _ _;positivity

def little (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => d*d ≤ n)

theorem complement_small (hd : d ∈ n.divisors) (hh : n < d*d) : n/d ∈ little n := by
  have hd' := (Nat.mem_divisors.mp hd).1
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have h0 := Nat.pos_of_dvd_of_pos hd' hn
  have h : n/d ≤ d := (Nat.div_lt_iff_lt_mul h0).mpr hh |>.le
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd',hn.ne'⟩,
    (Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_div_cancel' hd')⟩

theorem little_size (n : ℕ) : n.divisors.card ≤ 2*(little n).card := by
  let E := n.divisors.filter (fun d => ¬d*d ≤ n)
  have h : E.card ≤ (little n).card := by
    apply card_le_card_of_injOn (fun d => n/d)
    · intro d hd
      exact complement_small (mem_filter.mp hd).1 (lt_of_not_ge (mem_filter.mp hd).2)
    · intro i hi j hj he
      have h1 := (Nat.mem_divisors.mp (mem_filter.mp hi).1).1
      have h2 := (Nat.mem_divisors.mp (mem_filter.mp hj).1).1
      have h3 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp (mem_filter.mp hi).1).2
      have h4 := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h1) h3
      apply Nat.eq_of_mul_eq_mul_left h4
      exact (Nat.div_mul_cancel h1).trans ((Nat.div_mul_cancel h2).symm.trans
        ((congrArg (· * j) he).symm))
  have he : (little n).card + E.card = n.divisors.card := card_filter_add_card_filter_not ..
  omega

end LambertVariation.Sieve
