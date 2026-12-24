module

public import RareRepeats.LambertVariation.DivisorCost

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
/- The harmonic sum comparison is adapted from twinheterodox, Reciprocal mass of rational Lambert sums, Harmonic. -/
theorem log_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log v - log u ≤ (v-u)/u := by
  rw [← log_div hv.ne' hu.ne',sub_div,div_self hu.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem step (n : ℕ) (hn : 0 < n) :
    log ↑(n+1) - log ↑n ≤ 1/(n:ℝ) ∧
    1/(n:ℝ) ≤ log ↑(n+1) - log ↑n + (1/(n:ℝ) - 1/↑(n+1)) := by
  have h₁ := log_gap (show 0 < (n:ℝ) by positivity) (show 0 < (↑(n+1):ℝ) by positivity)
  have h₂ := log_gap (show 0 < (↑(n+1):ℝ) by positivity) (show 0 < (n:ℝ) by positivity)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at h₁
  rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)-(n+1) = -1 by ring,neg_div] at h₂
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨h₁,by linarith⟩

theorem sum_inv {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log b - log a ≤ ∑ m ∈ Ico a b, (1:ℝ)/m ∧
    ∑ m ∈ Ico a b, (1:ℝ)/m ≤ log b - log a + 1/a := by
  have h := sum_Ico_sub (fun n : ℕ => log n) hab
  have i := sum_Ico_sub (fun n : ℕ => -(1/(n:ℝ))) hab
  constructor
  · rw [← h]
    exact sum_le_sum fun n hn => (step n (ha.trans_le (mem_Ico.mp hn).1)).1
  calc
    _ ≤ ∑ m ∈ Ico a b, (log ↑(m+1) - log ↑m + (-(1/↑(m+1):ℝ) - -(1/(m:ℝ)))) := by
      apply sum_le_sum
      intro n hn
      linarith [(step n (ha.trans_le (mem_Ico.mp hn).1)).2]
    _ ≤ _ := by rw [sum_add_distrib,h,i]; linarith [show (0:ℝ) ≤ 1/b by positivity]

variable {S : Finset ℕ} {t u : ℝ}

theorem small_cost {k : ℕ} (hk : 1 ≤ k) (h : ∀ p ∈ S, Nat.Prime p ∧ p ≤ k) :
    harmonic S ≤ log k + 2 := by
  have he : S ⊆ Ico 1 (k+1) := fun p hp => mem_Ico.mpr
    ⟨(h p hp).1.one_le,Nat.lt_succ_of_le (h p hp).2⟩
  have ht := (sum_inv (a:=1) (by decide) (b:=k+1) (by omega)).2
  have hl := (step k hk).1
  have hp := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hk : (1:ℝ) ≤ k)
  refine le_trans (sum_le_sum_of_subset_of_nonneg he (f:=fun p : ℕ => (1:ℝ)/p)
    (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))) ?_
  rw [Nat.cast_one,log_one,div_one] at ht
  linarith

theorem large_cost (hu : 0 < u) (ht : u ≤ t)
    (h : ∀ p ∈ S, Nat.Prime p ∧ u < log p ∧ log p ≤ t) :
    harmonic S ≤ 16*(1+log t-log u) := by
  suffices ∀ k : ℕ, t ≤ k*u → harmonic S ≤ 16*(1+log t-log u) by
    exact this ⌈t/u⌉₊ ((div_le_iff₀ hu).mp (Nat.le_ceil _))
  intro k hk
  induction k generalizing t S with
  | zero => rw [Nat.cast_zero,zero_mul] at hk; linarith
  | succ k ih =>
    have ht0 := hu.trans_le ht
    by_cases hlo : t/4 ≤ u
    · exact (prime_band ht0 fun p hp =>
        ⟨(h p hp).1,hlo.trans_lt (h p hp).2.1,(h p hp).2.2⟩).trans
        (by linarith [log_le_log hu ht])
    have h₁ : u ≤ t/4 := (lt_of_not_ge hlo).le
    let T := S.filter fun p : ℕ => log p ≤ t/4
    let U := S.filter fun p : ℕ => ¬ log p ≤ t/4
    have h₂ : t/4 ≤ k*u := by push_cast at hk; linarith
    have h₃ : harmonic T ≤ 16*(1+log (t/4)-log u) := ih h₁ (by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      exact ⟨(h p ha).1,(h p ha).2.1,hb⟩) h₂
    have h₄ : harmonic U ≤ 16 := prime_band ht0 fun p hp => by
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      exact ⟨(h p ha).1,lt_of_not_ge hb,(h p ha).2.2⟩
    have h₅ : harmonic T + harmonic U = harmonic S := sum_filter_add_sum_filter_not ..
    rw [log_div ht0.ne' (by norm_num),show (4:ℝ)=2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)] at h₃
    linarith [log_two_lower]

theorem factor_cost {g : ℕ} (hg : 1 ≤ g) (h : ∀ p ∈ S, Nat.Prime p ∧ p ∣ g) :
    harmonic S ≤ 2*log g.divisors.card := by
  have hs : S ⊆ g.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2,by omega⟩
  have h1 : (S.card:ℝ) ≤ g.primeFactors.card := by exact_mod_cast card_le_card hs
  have h2 : harmonic S ≤ S.card := by
    rw [← mul_one (S.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => by
      rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (h p hp).1.one_le)
  have h3 := log_le_log (show 0 < penalty g by unfold penalty; positivity) (penalty_le (by omega))
  rw [penalty,log_pow] at h3
  linarith [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α:=ℝ) g.primeFactors.card)]

theorem allowed_cost {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) (hu : 0 < u) (ht : u ≤ t)
    (h : ∀ p ∈ S, Nat.Prime p ∧ log p ≤ t ∧ (p ≤ k ∨ p ∣ g ∨ u < log p)) :
    harmonic S ≤ log k + 2*log g.divisors.card + 18 + 16*(log t-log u) := by
  let T := S.filter fun p => ¬p ≤ k
  have h₁ := small_cost hk (S:=S.filter (· ≤ k)) (fun p hp =>
    ⟨(h p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
  have h₂ := factor_cost hg (S:=T.filter (· ∣ g)) (fun p hp =>
    ⟨(h p (mem_filter.mp (mem_filter.mp hp).1).1).1,(mem_filter.mp hp).2⟩)
  have h₃ := large_cost hu ht (S:=T.filter (fun p => ¬p ∣ g)) (by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    obtain ⟨ha,hb,hc⟩ := h _ h3
    exact ⟨ha,(hc.resolve_left h4).resolve_left h2,hb⟩)
  have h₄ : harmonic (S.filter (· ≤ k)) + harmonic T = harmonic S :=
    sum_filter_add_sum_filter_not ..
  have h₅ : harmonic (T.filter (· ∣ g)) + harmonic (T.filter (fun p => ¬ p ∣ g)) =
      harmonic T := sum_filter_add_sum_filter_not ..
  linarith

end LambertVariation.Sieve
