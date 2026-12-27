module
public import Patterns.Uniform

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open E257 E257.Sieve Real
variable {b Q C k R : ℕ} {f u : ℕ → ℤ}

theorem abs_contribution (hf : ∀ m, |f m| ≤ C) (n : ℕ) :
    |(contribution f n : ℝ)| ≤ (C:ℝ)*tau n := by
  rw [← Int.cast_abs,contribution,tau]
  have h : |∑ i ∈ n.divisors, f i| ≤ (C:ℤ) * n.divisors.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s:=n.divisors) fun i _ => hf i)
  exact_mod_cast h

theorem abs_tail (hb : 2 ≤ b) (hf : ∀ m, |f m| ≤ C) (hu : Integral b f Q u) (m : ℕ) :
    |(u m : ℝ)| ≤ (Q:ℝ)*C*T Set.univ b m := by
  rw [hu.eqn,abs_mul,Nat.abs_cast,mul_assoc,tail,← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h' := ((tail_series Set.univ hb m).mul_left (C:ℝ))
  rw [← h'.tsum_eq]
  have bound (i : ℕ) : ‖(contribution f (m+i+1):ℝ) / (b:ℝ)^(i+1)‖ ≤
      (C:ℝ) * ((F Set.univ (m+i+1):ℝ)*(1/(b:ℝ))^(i+1)) := by
    rw [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast,one_div,inv_pow,
      ← mul_assoc,div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa [F,wt,tau] using abs_contribution hf (m+i+1)
  have h := Summable.of_nonneg_of_le (fun i => norm_nonneg _) bound h'.summable
  exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum bound h'.summable)

namespace Switch
def priceFactor (Q C b k : ℕ) : ℝ := 2*(b:ℝ)^k*Q*C

theorem inexpensive (Q C b k : ℕ) :
    ∀ᶠ R : ℕ in atTop, priceFactor Q C b k * tailPrice b R < 1/2 := by
  have h := (tendsto_sum_nat_add (fun j => major j * (1/(b:ℝ))^j)).comp
    (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun R => priceFactor Q C b k * tailPrice b R) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,tailPrice] using h.const_mul (priceFactor Q C b k)
  exact ht.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))

theorem select {S G : Finset ℕ} (hb : 2 ≤ b) (hf : ∀ m, |f m| ≤ C) (hu : Integral b f Q u)
    (hR : priceFactor Q C b k * tailPrice b R < 1/2)
    (m : ℕ → ℕ) (hm : ∀ j > R, ∑ x ∈ S, tau (m x + j) ≤ major j * S.card)
    (hs : S.Nonempty) (hg : G ⊆ S) (hg' : (S.card:ℝ)/2 ≤ G.card) :
    ∃ x ∈ G, 2*(b:ℤ)^k*|u (m x+R)| < (b:ℤ)^R := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have h := mean_tail Set.univ hb m major (major_summable hb) (S:=S) (R:=R)
    (fun j hj => (sum_le_sum fun x _ => (F_bound Set.univ _).2).trans (hm j hj))
  change _ ≤ tailPrice b R * (S.card:ℝ) at h
  have h0 : 0 ≤ priceFactor Q C b k := by unfold priceFactor; positivity
  by_contra! hn
  have hsum : (G.card:ℝ) * (b:ℝ)^R ≤ priceFactor Q C b k * ∑ x ∈ S, T Set.univ b (m x+R) := by
    rw [mul_sum]
    refine le_trans (b:=∑ x ∈ G, priceFactor Q C b k * T Set.univ b (m x+R)) ?_
      (sum_le_sum_of_subset_of_nonneg hg fun x _ _ => mul_nonneg h0 (T_pos Set.univ hb _))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    have h1 : (b:ℝ)^R ≤ 2*(b:ℝ)^k*|(u (m x+R):ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hn x hx
    refine h1.trans ?_
    unfold priceFactor
    rw [mul_assoc (2*(b:ℝ)^k) (Q:ℝ),mul_assoc (2*(b:ℝ)^k)]
    exact mul_le_mul_of_nonneg_left (abs_tail hb hf hu _) (by positivity)
  have h' := mul_le_mul_of_nonneg_right hsum (show 0 ≤ (1/(b:ℝ))^R by positivity)
  rw [mul_assoc,← mul_pow,mul_one_div_cancel hb'.ne',one_pow,mul_one,mul_assoc] at h'
  have h'' := h'.trans (mul_le_mul_of_nonneg_left h h0)
  rw [← mul_assoc] at h''
  linarith [mul_lt_mul_of_pos_right hR hpos]

end Switch

end Patterns
