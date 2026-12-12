module

public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Totient
public import QZeta3.DenominatorSieve

@[expose] public section
noncomputable section
namespace LambertHeight.Sieve
open Filter Finset Real
open scoped Topology
abbrev Primes := Finset Nat.Primes

def density (P : Primes) := ∏ p ∈ P, (1 - ((p.val:ℝ)^2)⁻¹)

theorem density_lim : Tendsto density atTop (𝓝 (6/π^2)) := by
  let term : ℕ →*₀ ℝ := {
    toFun := fun n ↦ ((n:ℝ)^2)⁻¹
    map_one' := by simp
    map_mul' := by simp [mul_pow,mul_comm]
    map_zero' := by simp }
  have hs : Summable fun n ↦ ‖term n‖ := by
    refine (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).congr fun n ↦ ?_
    exact (Real.norm_of_nonneg (show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity)).symm
  have he : ∑' n : ℕ, term n = π^2/6 := by
    change ∑' n : ℕ, ((n:ℝ)^2)⁻¹ = π^2/6
    simpa only [one_div] using hasSum_zeta_two.tsum_eq
  have ht : Tendsto (fun P : Primes ↦ ∏ p ∈ P, (1-((p.val:ℝ)^2)⁻¹)⁻¹)
      atTop (𝓝 (∑' n, term n)) :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd hs
  rw [he] at ht
  change Tendsto (fun P : Primes ↦ ∏ p ∈ P, (1-((p.val:ℝ)^2)⁻¹)) atTop (𝓝 (6/π^2))
  simpa only [prod_inv_distrib,inv_inv,inv_div,density] using ht.inv₀ (by positivity)

def w (P : Primes) (n : ℕ) :=
  ∏ p ∈ P, (1 + if p.val ∣ n then -(p.val:ℝ)⁻¹ else 0)

theorem w_nonneg (P : Primes) (n : ℕ) : 0 ≤ w P n := by
  apply prod_nonneg
  intro p _
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
  split <;> linarith [inv_lt_one_of_one_lt₀ hp]

theorem totient_bound (P : Primes) (n : ℕ) : (n.totient:ℝ) ≤ n * w P n := by
  by_cases hn : n = 0
  · simp [hn]
  let U := (P.image (fun p ↦ p.val)).filter (· ∣ n)
  have hu : U ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact Nat.mem_primeFactors.mpr ⟨p.property,hq,hn⟩
  have hf (q : ℕ) (hq : q ∈ n.primeFactors) : 0 ≤ 1 - (q:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt)).le
  have ht := prod_le_prod_of_subset_of_le_one₀ hu hf (fun q _ _ ↦ sub_le_self 1 (by positivity))
  have he := congrArg (fun q : ℚ ↦ (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at he
  rw [he]
  refine mul_le_mul_of_nonneg_left (ht.trans_eq ?_) (Nat.cast_nonneg _)
  rw [show U = (P.image (fun p ↦ p.val)).filter (· ∣ n) by rfl,prod_filter,
    prod_image (show Function.Injective (fun p : Nat.Primes ↦ p.val) from
      fun _ _ e ↦ Subtype.ext e).injOn,w]
  exact prod_congr rfl fun p _ ↦ by split_ifs <;> simp [sub_eq_add_neg]

def period (P : Finset Nat.Primes) : ℕ := ∏ p ∈ P, p.val
theorem period_pos (P : Finset Nat.Primes) : 0 < period P :=
  prod_pos fun p _ ↦ p.property.pos

theorem period_dvd {P : Finset Nat.Primes} {n : ℕ} :
    period P ∣ n ↔ ∀ p ∈ P, p.val ∣ n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun a : Nat.Primes ↦ a.val) hp).trans h
  intro h
  have t : (∏ q ∈ P.image (fun p : Nat.Primes ↦ p.val), q) ∣ n := by
    apply prod_primes_dvd
    · intro q hq
      obtain ⟨p, _, rfl⟩ := mem_image.mp hq
      exact p.property.prime
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact h p hp
  have inj : Function.Injective (fun p : Nat.Primes ↦ p.val) := fun _ _ e ↦ Subtype.ext e
  rw [prod_image inj.injOn] at t
  exact t

theorem weight_sum (P Q : Finset Nat.Primes) (h : Q ⊆ P) :
    ∑ n ∈ Icc 1 (period P), (if period Q ∣ n then (1:ℝ) else 0) =
      (period P : ℝ) / period Q := by
  have hd : period Q ∣ period P := prod_dvd_prod_of_subset Q P (fun p ↦ p.val) h
  have hp := period_pos Q
  have hc : ((Icc 1 (period P)).filter (period Q ∣ ·)).card = period P / period Q := by
    rw [← show (Icc 1 (period P / period Q)).card = period P / period Q by simp [Nat.card_Icc]]
    refine card_bij' (fun a _ ↦ a / period Q) (fun a _ ↦ a * period Q) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨ha, had⟩ := mem_filter.mp ha
      obtain ⟨ha, hak⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha had) hp, Nat.div_le_div_right hak⟩
    · intro a ha
      obtain ⟨ha, hak⟩ := mem_Icc.mp ha
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hp, (Nat.le_div_iff_mul_le hp).mp hak⟩,
        dvd_mul_left _ _⟩
    · intro a ha
      exact Nat.div_mul_cancel (mem_filter.mp ha).2
    · intro a _
      exact Nat.mul_div_cancel a hp
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hc, Nat.cast_div hd (by positivity)]

theorem mean_factor (P : Primes) (u : Nat.Primes → ℝ) :
    ∑ n ∈ Icc 1 (period P), ∏ p ∈ P, (1 + if p.val ∣ n then u p else 0) =
      (period P:ℝ) * ∏ p ∈ P, (1 + u p / p.val) := by
  have ex (Q : Primes) (n : ℕ) : (∏ p ∈ Q, if p.val ∣ n then u p else 0) =
      (if period Q ∣ n then (1:ℝ) else 0) * ∏ p ∈ Q, u p := by
    split_ifs with h
    · rw [one_mul]
      exact prod_congr rfl fun p hp ↦ ite_eq_left (period_dvd.mp h p hp)
    · rw [period_dvd] at h
      push Not at h
      obtain ⟨p, hp, hn⟩ := h
      rw [zero_mul]
      exact prod_eq_zero hp (ite_eq_right hn)
  simp only [prod_one_add,ex]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun Q hQ ↦ ?_
  rw [← sum_mul,weight_sum P Q (mem_powerset.mp hQ),prod_div_distrib]
  simp only [period,Nat.cast_prod]
  ring

end LambertHeight.Sieve
