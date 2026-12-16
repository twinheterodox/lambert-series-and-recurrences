module

public import PrimeWords.Mass
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


theorem total (N : ℕ) :
    ∑ k ∈ range N, (1:ℝ)/2^(k+1) = 1-1/2^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ];ring

theorem select {Q : Finset ℕ} (hq : Q.Nonempty) (P : ℕ → Finset ℕ)
    (N L : ℕ) (F : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
    (size : ∀ k, 0 < k → #(P k) ≤ 2^L)
    (avg : ∀ k, 0 < k → k ≤ N → ∀ x ∈ P k, ∑ t ∈ Q, (2:ℝ)^(F k x t) ≤ #Q*2^(A k)) :
    ∃ t ∈ Q, ∀ k, 0 < k → k ≤ N → ∀ x ∈ P k, F k x t ≤ A k + L + k := by
  let f := fun k x t => (2:ℝ)^(F k x t) / 2^(A k + L + k)
  have nn (k x t) : 0 ≤ f k x t := by unfold f; positivity
  let H := fun i t => ∑ x ∈ P (i+1), f (i+1) x t
  have hn (i t) : 0 ≤ H i t := sum_nonneg fun _ _ => nn _ _ _
  have step (i) (hi : i ∈ range N) :
      ∑ t ∈ Q, H i t ≤ (#Q:ℝ) * (1/2^(i+1)) := by
    unfold H f
    rw [sum_comm]
    simp_rw [← sum_div]
    rw [sum_div]
    let k := i+1
    have hk : 0 < k := Nat.succ_pos _
    refine (sum_le_sum (s:=P k) (fun x hx => div_le_div_of_nonneg_right
      (avg k hk (mem_range.mp hi) x hx) (by positivity : (0:ℝ) ≤ 2^(A k + L + k)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have siz : (#(P k):ℝ) ≤ 2^L := by exact_mod_cast size k hk
    refine (mul_le_mul_of_nonneg_right siz (by positivity)).trans ?_
    rw [pow_add,pow_add]
    change _ ≤ (#Q:ℝ) * (1/2^k)
    exact le_of_eq (by field_simp)
  have bound : ∑ t ∈ Q, ∑ i ∈ range N, H i t ≤ ∑ _ ∈ Q, (1:ℝ) := by
    rw [sum_comm,sum_const,nsmul_eq_mul]
    refine (sum_le_sum step).trans ?_
    rw [← mul_sum,total]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  obtain ⟨t,ht,h⟩ := exists_le_of_sum_le hq bound
  refine ⟨t,ht,?_⟩
  rintro (_|k) hk hN x hx
  · omega
  have hh := (single_le_sum (f:=fun i => H i t) (fun i _ => hn i t)
    (mem_range.mpr (show k < N by omega))).trans h
  have he := (single_le_sum (f:=fun x => f (k+1) x t) (fun x _ => nn _ _ _) hx).trans hh
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ((div_le_one (by positivity)).mp he)


end Screen

end PrimeWords
