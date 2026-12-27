module
public import Subsum.Sieve

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {S : Finset ℕ} {D q k a : ℕ} {x y : ℝ}

theorem ratio_lower (hs : ∀ t ∈ S, Nat.Prime t) : 1 / ((#S:ℝ)+1) ≤ ratio S := by
  induction S using Finset.induction_on_max with
  | empty => simp [ratio]
  | @insert p S hh ih =>
    have hn : p ∉ S := fun h => (hh p h).false
    have ht : ∀ t ∈ S, Nat.Prime t := fun t h => hs t (mem_insert_of_mem h)
    have hp := (hs p (mem_insert_self ..)).two_le
    have he : S ⊆ Ico 2 p := fun t h => mem_Ico.mpr ⟨(ht t h).two_le,hh t h⟩
    have hb := card_le_card he
    rw [Nat.card_Ico] at hb
    have hk : (#S:ℝ)+2 ≤ p := by exact_mod_cast (show #S+2 ≤ p by omega)
    rw [ratio,prod_insert hn,← ratio,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    have hu : ((p:ℝ))⁻¹ ≤ 1/((#S:ℝ)+2) := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by positivity) hk
    refine le_trans ?_ (mul_le_mul (sub_le_sub_left hu 1) (ih ht) (by positivity) ?_)
    · field_simp
      linarith
    · have : 1 ≤ (p:ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ this)

theorem ratio_totient (q : ℕ) : (q.totient:ℝ) = q * ratio q.primeFactors := by
  have h := congrArg (Rat.cast (K:=ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  exact h

theorem many_factors (hq : 0 < q) (hd : q ≤ 2^D) (k : ℕ) :
    k * (#q.primeFactors - 2^k) ≤ D := by
  let T := q.primeFactors.filter (2^k ≤ ·)
  have he : q.primeFactors ⊆ range (2^k) ∪ T := fun p hp =>
    mem_union.mpr ((lt_or_ge p (2^k)).imp mem_range.mpr fun h => mem_filter.mpr ⟨hp,h⟩)
  have hh := (card_le_card he).trans (card_union_le ..)
  rw [card_range] at hh
  have ht : 2^(k * #T) ≤ q := by
    rw [pow_mul,← prod_const]
    refine (prod_le_prod (fun p hp => (mem_filter.mp hp).2)).trans ?_
    exact Nat.le_of_dvd hq (dvd_trans (prod_dvd_prod_of_subset T q.primeFactors (fun i => i) (filter_subset ..))
      (Nat.prod_primeFactors_dvd q))
  have hi := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (ht.trans hd)
  exact (Nat.mul_le_mul_left k (by omega : #q.primeFactors - 2^k ≤ #T)).trans hi

theorem few_factors (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D) :
    #q.primeFactors ≤ D/2 := by
  have := many_factors hq hd 8
  norm_num at this
  omega

theorem phi_lower (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D) :
    (q:ℝ) ≤ q.totient * (D:ℝ) := by
  have ht : (#q.primeFactors:ℝ)+1 ≤ D := by
    exact_mod_cast (show #q.primeFactors+1 ≤ D by have := few_factors hq hd hD; omega)
  have hp := ratio_lower (S:=q.primeFactors) fun _ h => Nat.prime_of_mem_primeFactors h
  have hh := (div_le_iff₀ (by positivity)).mp hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  rw [ratio_totient,mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hh

def reduced (q : ℕ) (x y : ℝ) := screened q.primeFactors x y

theorem reduced_mem (hq : 0 < q) (hx : 0 ≤ x) :
    a ∈ reduced q x y ↔ x < a ∧ (a:ℝ) ≤ y ∧ a.Coprime q := by
  rw [reduced,screened_mem hx]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h => (Nat.coprime_of_dvd fun p hp hd => h p
    (hp.mem_primeFactors hd hq.ne')).symm, fun h p hp hd =>
    Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt hd
      (Nat.dvd_of_mem_primeFactors hp) h⟩

theorem reduced_bound (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    |(#(reduced q x y):ℝ) - (y-x)*ratio q.primeFactors| ≤ 2^(D/2) :=
  (screen_est (fun _ h => Nat.prime_of_mem_primeFactors h) hx hy).trans
    (pow_le_pow_right₀ (by norm_num) (few_factors hq hd hD))

end Subsum
