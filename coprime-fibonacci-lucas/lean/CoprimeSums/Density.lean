module

public import CoprimeSums.Estimate

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve
open Real

variable {S : Finset ℕ} {m : ℕ → ℕ} {B : ℕ → Finset ℕ}

theorem Valid.product (h : Valid m B S) : 1 ≤ V m B S * U m B S := by
  unfold V U
  rw [← prod_mul_distrib]
  apply one_le_prod₀
  intro i hi
  nlinarith [p_nn m B i, h.small i hi]

theorem upper_product {A : ℕ} (ha : ∑ i ∈ S, p m B i ≤ A) :
    U m B S ≤ (2:ℝ)^(4*A) := by
  have hh : exp (1/2) ≤ 2 := by
    have he := Real.add_one_le_exp (-(1/2))
    rw [exp_neg] at he
    have hg : (1:ℝ)/2 ≤ (exp (1/2))⁻¹ := by linarith
    exact (le_inv_comm₀ (by norm_num) (exp_pos _)).mp hg |>.trans (by norm_num)
  calc
    U m B S ≤ ∏ i ∈ S, exp (2*p m B i) := by
      apply prod_le_prod₀
      · intro i _
        linarith [p_nn m B i]
      · intro i _
        rw [add_comm]
        exact add_one_le_exp _
    _ = exp (2 * ∑ i ∈ S, p m B i) := by rw [← exp_sum, mul_sum]
    _ ≤ exp ((↑(4*A : ℕ) : ℝ)*(1/2)) := by
      rw [exp_le_exp]
      push_cast
      linarith
    _ = exp (1/2) ^ (4*A) := exp_nat_mul _ _
    _ ≤ (2:ℝ)^(4*A) := by gcongr

theorem power_budget {A k : ℕ} (h : Valid m B S)
    (ha : ∑ i ∈ S, p m B i ≤ A) (hk : 8*A+2 ≤ k) :
    U m B S * (1/2)^k ≤ V m B S / 4 := by
  have hV := h.bounds.1
  have hU : 0 < U m B S := lt_of_lt_of_le zero_lt_one h.bounds.2.2
  have hh : U m B S * U m B S * 4 ≤ (2:ℝ)^k := by
    calc
      _ ≤ (2:ℝ)^(4*A) * 2^(4*A) * 4 := by
        have ht := upper_product ha
        gcongr
      _ = (2:ℝ)^(8*A+2) := by rw [← pow_add, show 8*A+2=4*A+4*A+2 by omega, pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have hf := mul_le_mul_of_nonneg_left hh hV.le
  have hg := mul_le_mul_of_nonneg_right h.product (by positivity : 0 ≤ U m B S * 4)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

structure Budget (m : ℕ → ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) (Z A k : ℕ)
    : Prop extends Valid m B S where
  mass : ∑ i ∈ S, p m B i ≤ A
  depth : 8*A + 2 ≤ k
  size : cost B S ^ k * 4 * 2^(4*A) ≤ Z

variable {Z A k : ℕ}

theorem Budget.mono (h : Budget m B S Z A k) {T : Finset ℕ} (ht : T ⊆ S) :
    Budget m B T Z A k := by
  refine ⟨h.toValid.mono ht, (sum_le_sum_of_subset_of_nonneg ht
    fun i _ _ => p_nn m B i).trans h.mass, h.depth, ?_⟩
  have hc : 0 ≤ cost B T := zero_le_one.trans (cost_ge B T)
  have he : cost B T ≤ cost B S := by
    unfold cost
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)) _
  exact le_trans (by gcongr) h.size

theorem Budget.bounds_count (h : Budget m B S Z A k) (M a : ℕ)
    (hM : 0 < M) (hz : M ≤ Z) (co : ∀ i ∈ S, M.Coprime (m i)) :
    (Z:ℝ)^2 / M * V m B S / 2 ≤ C m B S (Z^2) M a ∧
    C m B S (Z^2) M a ≤ 2 * ((Z:ℝ)^2 / M) * V m B S := by
  have hV := h.toValid.bounds.1
  have hk := power_budget h.toValid h.mass h.depth
  have hC : 0 ≤ cost B S := zero_le_one.trans (cost_ge B S)
  have h1 : cost B S ^ k * 4 ≤ Z * V m B S := by
    calc
      _ ≤ cost B S ^ k * 4 * (V m B S * U m B S) := le_mul_of_one_le_right
        (by positivity) h.toValid.product
      _ = cost B S ^ k * 4 * U m B S * V m B S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (upper_product h.mass)
        (by positivity)).trans h.size) hV.le
  have h2 : (Z : ℝ) ≤ (Z:ℝ)^2 / M := by
    rw [le_div_iff₀ (by positivity), sq]
    gcongr
  have h3 := mul_le_mul_of_nonneg_right h2 hV.le
  have h4 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (Z:ℝ)^2 / M)
  have he := abs_le.mp (discrepancy h.toValid (Z^2) M a k hM co)
  rw [Nat.cast_pow] at he
  constructor <;> linarith

theorem Budget.ratio (h : Budget m B S Z A k) (hz : 0 < Z) (i a : ℕ)
    (hp : 0 < m i) (hs : m i ≤ Z) (co : ∀ j ∈ S, i ≠ j → (m i).Coprime (m j)) :
    C m B S (Z^2) (m i) a ≤ 8 * C m B S (Z^2) 1 0 / m i := by
  have he := (h.bounds_count 1 0 (by decide) hz (fun _ _ => Nat.coprime_one_left _)).1
  rw [Nat.cast_one, div_one] at he
  have hu := ((h.mono (erase_subset i S)).bounds_count (m i) a hp hs
    fun j hj => co j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm).2
  have hc : C m B S (Z^2) (m i) a ≤ C m B (S.erase i) (Z^2) (m i) a := by
    unfold C
    gcongr
    intro t ht
    have ht' := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht'.1, ht'.2.1, fun j hj => ht'.2.2 j (mem_erase.mp hj).2⟩
  have hv : V m B (S.erase i) ≤ 2 * V m B S := by
    by_cases hi : i ∈ S
    · have h0 := (h.toValid.mono (erase_subset i S)).bounds.1
      have hh : V m B S = (1 - p m B i) * V m B (S.erase i) := (mul_prod_erase _ _ hi).symm
      rw [hh]
      nlinarith [h.toValid.small i hi]
    · rw [erase_eq_of_notMem hi]
      linarith [h.toValid.bounds.1]
  refine (hc.trans hu).trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (Z:ℝ)^2)]

end Sieve
end CoprimeSums
