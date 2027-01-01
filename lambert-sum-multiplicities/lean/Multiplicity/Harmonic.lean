module
public import Multiplicity.Mean

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

variable {S : Finset ℕ} {i : Row} {W X J e r h j p : ℕ} {T : ℝ}

def fixed (W r : ℕ) (i : Row) (j : ℕ) := (poly i r+j).gcd W
def limit (T : ℝ) (j : ℕ) := exp (T/(1600000*j^10))

theorem Sample.fix (s : Sample X W r h J e T S) (i : Row) (j : ℕ) {x : ℕ} (hx : x ∈ S) :
    (poly i x+j).gcd W = fixed W r i j :=
  ((poly_mod i (s.primes x hx).2.2.2).add_right j).gcd_eq

theorem Sample.small (s : Sample X W r h J e T S) (hi : i ∈ rows h) (hj : 0 < j)
    {x : ℕ} (hx : x ∈ S) (hp : p.Prime) (hpj : 16*j < p) (hl : (p:ℝ) ≤ limit T j)
    (hd : p ∣ poly i x+j) : p ∣ W*e := by
  have ht := zero_lt_one.trans s.big
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  rcases le_or_gt j J with hm|hm
  · refine s.avoids x hx i hi j hj hm p hp hpj (hl.trans ?_) hd
    rw [limit,E257.Sieve.Z,cut,divisor_low hm,exp_le_exp]
    norm_num
    exact div_le_div_of_nonneg_left ht.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj1 (by decide : 4 ≤ 10)) (by norm_num))
  have ht' := s.length.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm.le) 10)
  have he : limit T j < 2 := by
    refine lt_of_lt_of_le (exp_lt_exp.mpr ?_) exp_half_le_two
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact False.elim ((Nat.cast_le.mpr hp.two_le : ((2:ℕ):ℝ) ≤ p).not_gt
    (by simpa using hl.trans_lt he))

theorem Sample.harmonic (s : Sample X W r h J e T S) (hi : i ∈ rows h) (hj : 0 < j)
    {a : ℝ} (ha : (fixed W r i j:ℝ) ≤ a) :
    E257.Sieve.harmonic (possible S (remPart W i j) (level T)) ≤
      16*j*(a*2)*(3200001*j^10) := by
  have ht := zero_lt_one.trans s.big
  have hg : 0 < fixed W r i j := Nat.gcd_pos_of_pos_right _ s.pos
  have hz : 1 < limit T j := one_lt_exp_iff.mpr (by positivity)
  have hy : 1 ≤ level T := one_le_exp_iff.mpr (by positivity)
  have hτ : tau (fixed W r i j*e) ≤ a*2 := by
    refine (tau_mul _ _).trans ?_
    rw [tau_prime s.extra]
    exact mul_le_mul_of_nonneg_right ((tau_le_self _).trans ha) (by norm_num)
  have hr : (1+Real.log (level T)+Real.log (limit T j))/Real.log (limit T j) ≤ 3200001*j^10 := by
    rw [level, limit,log_exp,log_exp]
    have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hu : 1 ≤ (j:ℝ)^10 := one_le_pow₀ hj₁
    field_simp
    nlinarith [s.big,mul_le_mul_of_nonneg_right s.big.le ((by positivity) : 0 ≤ (j:ℝ)^10)]
  refine le_trans (rough_weight (possible_down S (remPart W i j) (level T))
    (show 1 ≤ 16*j by omega) (Nat.mul_pos hg s.extra.pos) hy hz
    (fun d hd => (Nat.cast_le.mpr ((in_possible d).mp hd).1.2).trans
      (Nat.floor_le (zero_le_one.trans hy))) ?_) ?_
  · intro d hd p hp hpd hpj hpl
    obtain ⟨_,x,hx,hdx⟩ := (in_possible _).mp hd
    have hdv := (hpd.trans hdx).trans (rem_dvd _ _ _ _)
    rcases hp.dvd_mul.mp (s.small hi hj hx hp hpj hpl hdv) with hw|he
    · rw [← s.fix i j hx]
      exact dvd_mul_of_dvd_left (Nat.dvd_gcd hdv hw) _
    exact dvd_mul_of_dvd_right he _
  · push_cast
    have hn := tau_nn (fixed W r i j*e)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hτ (by positivity)) hr
      (div_nonneg (by linarith [log_nonneg hy,log_pos hz]) (log_pos hz).le)
      (mul_nonneg (by positivity) (hn.trans hτ))

end
end Multiplicity.Primes
