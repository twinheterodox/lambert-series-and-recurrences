module

public import RareRepeats.LambertVariation.PrimeCost

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

/-- Logarithmic cutoff t. At each recursion the cutoff is divided by four,
while the permitted number of residue classes doubles. -/
structure Legal (A : Rules) (S : Finset ℕ) (m : ℕ) (t : ℝ) : Prop where
  fit : Fit A S
  size : ∀ p ∈ S, log p ≤ t
  balance : ∀ p ∈ S, ((A p).card:ℝ)^2 * log p ≤ (m:ℝ)^2*t

variable {A : Rules} {S T : Finset ℕ} {t : ℝ} {m : ℕ}

theorem Legal.sub (h : Legal A S m t) (hs : T ⊆ S) : Legal A T m t :=
  ⟨h.fit.sub hs,fun p hp => h.size p (hs hp),fun p hp => h.balance p (hs hp)⟩

theorem Legal.next (h : Legal A S m t) :
    Legal A (S.filter fun p => log p ≤ t/4) (2*m) (t/4) := by
  refine ⟨h.fit.sub (filter_subset ..),fun p hp => (mem_filter.mp hp).2,?_⟩
  intro p hp
  refine (h.balance p (mem_filter.mp hp).1).trans_eq ?_
  push_cast; ring

theorem Legal.cost_le (h : Legal A S m t) (ht : log 2 ≤ t) : cost A S ≤ exp (3*t) := by
  have hp (p) (hh : p ∈ S) : (p:ℝ) ≤ exp t :=
    (log_le_iff_le_exp (by exact_mod_cast (h.fit.primes _ hh).pos)).mp (h.size p hh)
  have hi : S ⊆ Icc 1 ⌊exp t⌋₊ := fun p hh =>
    mem_Icc.mpr ⟨(h.fit.primes _ hh).one_le,Nat.le_floor (hp p hh)⟩
  have ha : (S.card:ℝ) ≤ exp t := by
    have hf := card_le_card hi
    rw [Nat.card_Icc] at hf
    exact (show (S.card:ℝ) ≤ ⌊exp t⌋₊ by exact_mod_cast (show S.card ≤ ⌊exp t⌋₊ by omega)).trans
      (Nat.floor_le (exp_pos _).le)
  have hs : ∑ p ∈ S, ((A p).card:ℝ) ≤ exp t * exp t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hh
    exact le_trans (by exact_mod_cast (card_le_card (h.fit p hh).2.1).trans (card_range p).le)
      (hp p hh)
  have hx := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp ht
  rw [show 3*t=t+(t+t) by ring,exp_add,exp_add,cost]
  have hu := mul_le_mul hx hx (by norm_num) (exp_pos _).le
  nlinarith only [hu,hs,mul_le_mul_of_nonneg_right hx (mul_pos (exp_pos t) (exp_pos t)).le]

theorem Legal.mass_le (h : Legal A S m t) (ht : 0 < t)
    (hs : ∀ p ∈ S, t/4 < log p) : mass A S ≤ 32*m := by
  have h1 := prime_band ht (fun p hp => ⟨h.fit.primes p hp,hs p hp,h.size p hp⟩)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(m:ℝ) by positivity)
  rw [mul_sum] at h2
  refine le_trans (sum_le_sum ?_) (h2.trans_eq (by ring))
  intro p hp
  have hc : ((A p).card:ℝ) ≤ 2*m := by
    have ha := (mul_le_mul_of_nonneg_left (hs p hp).le
      (sq_nonneg ((A p).card:ℝ))).trans (h.balance p hp)
    have hb : ((A p).card:ℝ)^2 ≤ (2*(m:ℝ))^2 := by
      apply (mul_le_mul_iff_left₀ ht).mp
      nlinarith only [ha]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [rate,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right hc (by positivity)

theorem exp_small (hm : 0 < m) : exp (-(8:ℝ)*m) ≤ 1/16 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h1 := Real.add_one_le_exp (4*(m:ℝ))
  have h2 : (5:ℝ) ≤ exp (4*m) := by linarith
  rw [show 8*(m:ℝ) = 4*m+4*m by ring,exp_add]
  nlinarith

theorem Legal.layer (h : Legal A S m t) (ht : log 2 ≤ t)
    (hs : ∀ p ∈ S, t/4 < log p) :
    Nonempty (Bounds A S (exp (1536*m*t)) (exp (-16*m)*vol A S)) := by
  have ht' : 0 < t := by linarith [log_two_lower]
  obtain ⟨H⟩ := relative_band h.fit (k:=512*m) (by
    push_cast;linarith [h.mass_le ht' hs])
  apply H.relax
  · refine (pow_le_pow_left₀ (zero_le_one.trans (one_cost ..)) (h.cost_le ht) _).trans_eq ?_
    rw [← exp_nat_mul]
    push_cast; congr 1;ring
  · apply mul_le_mul_of_nonneg_right _ h.fit.vol_pos.le
    rw [exp_le_exp]
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]

end LambertVariation.Sieve
