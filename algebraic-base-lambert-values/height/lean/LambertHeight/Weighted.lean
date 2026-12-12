module

public import LambertHeight.Sieve

@[expose] public section
noncomputable section
namespace LambertHeight.Sieve
open Finset Real QZeta3

/- The low and high denominator estimates of QZeta3.DenominatorSieve
with an arbitrary finite prime sieve. Adapted from
uplift-universal-inc/qzeta_3-irrationality, revision d12d56f. -/
variable (P : Primes)

theorem weighted_cApp_totient_low (K d : ℕ) (hd : 2*d ≤ K) :
    (cApp K d : ℝ)*(Nat.totient d : ℝ) ≤ lowCost K d * w P d := by
  by_cases hd0 : d=0
  · simp only [hd0, Nat.totient_zero, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by simp [lowCost]; positivity) (w_nonneg P 0)
  have hdpos : (0 : ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hc : (cApp K d : ℝ) ≤ (K : ℝ)^2/(4*d)+2*K+17*d/16+1 := by
    unfold cApp
    simp only [hd, ite_true]
    have h := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (K : ℚ)^2/(4*d)+2*K+17*d/16 by positivity)
    have hr := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at hr
    exact hr.le
  have hphi := totient_bound P d
  calc (cApp K d : ℝ)*(Nat.totient d : ℝ)
      ≤ ((K : ℝ)^2/(4*d)+2*K+17*d/16+1)*(d*w P d) :=
        mul_le_mul hc hphi (by positivity) (by positivity)
    _ = lowCost K d * w P d := by unfold lowCost; field_simp; ring

theorem weighted_cApp_totient_high (K d : ℕ) (hd : K < 2*d) (hdK : d ≤ K) :
    (cApp K d : ℝ)*(Nat.totient d : ℝ) ≤ highCost K d * w P d := by
  have hc : (cApp K d : ℝ) = 5*((K : ℝ)-d)+3 := by
    simp [cApp, show ¬2*d≤K by omega, Nat.cast_sub hdK]
  rw [hc]
  have h0 : (0 : ℝ) ≤ 5*((K : ℝ)-d)+3 := by
    have : (d : ℝ) ≤ K := by exact_mod_cast hdK
    linarith
  calc _ ≤ (5*((K : ℝ)-d)+3)*(d*w P d) :=
      mul_le_mul_of_nonneg_left (totient_bound P d) h0
    _ = highCost K d*w P d := by unfold highCost; ring

theorem weighted_sieve_low_sum (K M : ℕ) :
    (∑ d ∈ range M, lowCost K d*w P d) =
      (K : ℝ)^2/4 * (∑ d ∈ range M, w P d) +
      (2*K+1)*(∑ d ∈ range M, w P d*d) +
      17/16*(∑ d ∈ range M, w P d*(d : ℝ)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold lowCost
  ring

theorem weighted_sieve_high_sum (K M : ℕ) :
    (∑ d ∈ range M, highCost K d*w P d) =
      (5*(K : ℝ)+3)*(∑ d ∈ range M, w P d*d) -
      5*(∑ d ∈ range M, w P d*(d : ℝ)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold highCost
  ring

theorem weighted_sum_cApp_totient_sieve (K : ℕ) :
    (∑ d ∈ Icc 1 K, (cApp K d : ℝ)*(Nat.totient d : ℝ)) ≤
    (∑ d ∈ range (K/2+1), lowCost K d*w P d) +
    (∑ d ∈ range (K+1), highCost K d*w P d) -
    (∑ d ∈ range (K/2+1), highCost K d*w P d) := by
  have hI : Icc 1 K = Ico 1 (K+1) := by ext d; simp
  rw [hI, Finset.sum_Ico_eq_sub _ (by omega)]
  simp only [Finset.sum_range_one, Nat.totient_zero, Nat.cast_zero, mul_zero, sub_zero]
  have hsplit : K+1 = (K/2+1)+((K+1)-(K/2+1)) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hlo : (∑ d ∈ range (K/2+1), (cApp K d : ℝ)*(Nat.totient d : ℝ)) ≤
      ∑ d ∈ range (K/2+1), lowCost K d*w P d := by
    apply Finset.sum_le_sum
    intro d hd
    exact weighted_cApp_totient_low P K d (by have := Finset.mem_range.mp hd; omega)
  have hhi : (∑ i ∈ range ((K+1)-(K/2+1)),
      (cApp K (K/2+1+i) : ℝ)*(Nat.totient (K/2+1+i) : ℝ)) ≤
      ∑ i ∈ range ((K+1)-(K/2+1)), highCost K (K/2+1+i)*w P (K/2+1+i) := by
    apply Finset.sum_le_sum
    intro d hd
    apply weighted_cApp_totient_high P K (K/2+1+d)
    · omega
    · have := Finset.mem_range.mp hd; omega
  have hh := Finset.sum_range_add (fun d => highCost K d*w P d)
    (K/2+1) ((K+1)-(K/2+1))
  rw [← hsplit] at hh
  linarith

end LambertHeight.Sieve
