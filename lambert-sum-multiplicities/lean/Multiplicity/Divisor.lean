module
public import Multiplicity.Carry

@[expose] public section
namespace Multiplicity
open Finset LargeBases E257.Sieve Filter
noncomputable section

theorem exponent_bound (k : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ a : ℕ, ((a:ℝ)+1)^k ≤ D*2^a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨(n:ℝ)^k+2,by have : (0:ℝ) ≤ (n:ℝ)^k := (by positivity); linarith,?_⟩
  intro a
  have h2 : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  rcases le_or_gt n (a+1) with h | h
  · have hv := (div_lt_one (by positivity : (0:ℝ) < 2^(a+1))).mp (hn _ h)
    rw [Nat.cast_add,Nat.cast_one,pow_succ] at hv
    nlinarith [show (0:ℝ) ≤ (n:ℝ)^k*(2:ℝ)^a by positivity]
  · have hv : ((a:ℝ)+1)^k ≤ (n:ℝ)^k := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast h.le) k
    exact hv.trans ((by linarith : (n:ℝ)^k ≤ (n:ℝ)^k+2).trans
      (le_mul_of_one_le_right (by positivity) h2))

theorem divisor_power (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, tau n ^ k ≤ C*n ∨ n = 0 := by
  obtain ⟨D,hD,hd⟩ := exponent_bound k
  have hD' : 0 ≤ D := by linarith
  refine ⟨D^(2^k),one_le_pow₀ hD,fun n => ?_⟩
  by_cases hn : n = 0
  · exact Or.inr hn
  left
  let S := n.primeFactors
  let small := S.filter (· < 2^k)
  have hs : small.card ≤ 2^k := by
    simpa only [card_range] using card_le_card (show small ⊆ range (2^k) from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hloc (p : ℕ) (hp : p ∈ S) :
      ((n.factorization p:ℝ)+1)^k ≤ (if p < 2^k then D else 1)*(p:ℝ)^n.factorization p := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split
    · exact (hd _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 _) hD')
    next h =>
      rw [one_mul]
      have ha : ∀ a : ℕ, (a:ℝ)+1 ≤ 2^a := by
        intro a
        induction a with
        | zero => simp
        | succ a ih => rw [Nat.cast_succ,pow_succ]; linarith [Nat.cast_nonneg (α:=ℝ) a]
      apply (pow_le_pow_left₀ (by positivity) (ha _) k).trans
      rw [← pow_mul,mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast le_of_not_gt h) _
  have hprod : (∏ p ∈ S, (p:ℝ)^n.factorization p) = n := by
    exact_mod_cast (show (∏ p ∈ S, p^n.factorization p) = n by
      rw [← Nat.prod_factorization_eq_prod_primeFactors (n:=n) (· ^ ·),Nat.prod_factorization_pow_eq_self hn])
  unfold tau
  rw [Nat.card_divisors hn,Nat.cast_prod,← prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  apply (Finset.prod_le_prod₀ (fun _ _ => by positivity) hloc).trans
  rw [prod_mul_distrib,hprod,← prod_filter,prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hs) (by positivity)

theorem uniform_tau (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∃ A : ℝ, 0 < A ∧ 4*A^2 < b ∧
      ∀ d ≤ 4*b^k+2, ∀ j : ℕ, tau (d+j+1) ≤ A*((j:ℝ)+1) := by
  obtain ⟨C,hC,hc⟩ := divisor_power (2*(k+1))
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (7*C*16^(k+1)))] with b hb hbig
  let A := Real.sqrt b / 4
  have ha : 0 < A := by unfold A; positivity
  have he : A^2 = (b:ℝ)/16 := by
    unfold A
    rw [div_pow,Real.sq_sqrt (by positivity)]
    norm_num
  refine ⟨A,ha,by rw [he]; have : (0:ℝ) < b := (by positivity); linarith,?_⟩
  intro d hd j
  have hA : 7*C*(b:ℝ)^k ≤ A^(2*(k+1)) := by
    rw [pow_mul,he,div_pow,le_div_iff₀ (by positivity),pow_succ]
    convert mul_le_mul_of_nonneg_right hbig (pow_nonneg (Nat.cast_nonneg b) k) using 1 <;> ring
  have hl : (d:ℝ) + j + 1 ≤ 7 * (b:ℝ)^k * (j+1) := by
    have hh : (d:ℝ) ≤ 4 * (b:ℝ)^k + 2 := by exact_mod_cast hd
    have h1 : (1:ℝ) ≤ (b:ℝ)^k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ b by omega))
    nlinarith [le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) j) h1]
  apply le_of_pow_le_pow_left₀ (n:=2*(k+1)) (by omega) (by positivity)
  apply ((hc (d+j+1)).resolve_right (by omega)).trans
  push_cast
  rw [mul_pow]
  have h1 : (j:ℝ)+1 ≤ ((j:ℝ)+1)^(2*(k+1)) := le_self_pow₀ (by simp) (by omega)
  exact (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ C)).trans
    (by convert mul_le_mul hA h1 (by positivity) (by positivity) using 1; ring)

end
end Multiplicity
