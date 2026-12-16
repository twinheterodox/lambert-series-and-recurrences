module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset Nat

/-- The disjoint-product argument works without primality of the moduli. -/
theorem times_factorial {p : ℕ} (hp : 0<p) (m : ℕ) : p^m ∣ (m*p)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (m+1)*p = (m*p+p-1)+1 := by rw [Nat.add_mul];omega
    rw [pow_succ',he,Nat.factorial_succ,← he]
    exact Nat.mul_dvd_mul (dvd_mul_left _ _) (ih.trans
      (Nat.factorial_dvd_factorial (by omega)))

theorem disjoint_product (S : Finset ℕ) (hs : (S:Set ℕ).Pairwise Nat.Coprime)
    (hp : ∀ p ∈ S, 0 < p) (N : ℕ) :
    ∏ p ∈ S, p^(N/p) ≤ N^N := by
  apply le_trans _ (Nat.factorial_le_pow N)
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply prod_dvd_of_isRelPrime
  · intro i hi j hj h d hd he
    have hc := (hs hi hj h).pow (N/i) (N/j)
    exact isUnit_iff_dvd_one.mpr (hc.gcd_eq_one ▸ Nat.dvd_gcd hd he)
  intro p h
  exact (times_factorial (hp p h) _).trans
    (Nat.factorial_dvd_factorial (Nat.div_mul_le_self _ _))

theorem reciprocal_band (S : Finset ℕ) (A : ℕ) (ha : 1 < A)
    (hc : (S:Set ℕ).Pairwise Nat.Coprime)
    (hs : ∀ p ∈ S, A < p ∧ p ≤ A^2) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 := by
  let N := A^2
  have hn : 0 < N := by unfold N; positivity
  have hp (p) (h : p ∈ S) := Nat.zero_lt_of_lt (hs p h).1
  have ht : A^(∑ p ∈ S, N/p) ≤ A^(2*N) := by
    calc
      _ = ∏ p ∈ S, A^(N/p) := by rw [prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ S, p^(N/p) := prod_le_prod (fun p hp =>
        Nat.pow_le_pow_left (hs p hp).1.le _)
      _ ≤ N^N := disjoint_product S hc hp _
      _ = _ := by rw [pow_mul]
  have hsum := (Nat.pow_le_pow_iff_right ha).mp ht
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2*((N/p:ℕ):ℝ) := by
      apply sum_le_sum
      intro p h
      have h₁ : p ≤ N := (hs p h).2
      have h₂ : N/p ≥ 1 := (Nat.le_div_iff_mul_le (hp p h)).mpr (by simpa)
      have h₃ : N ≤ (2*(N/p))*p := by
        have h₄ := Nat.lt_mul_div_succ N (hp p h)
        rw [mul_comm]
        exact h₄.le.trans (Nat.mul_le_mul_left _ (by omega))
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast hp p h : (0:ℝ) < p)]
      exact_mod_cast h₃
    _ ≤ _ := by
      rw [← mul_sum,← Nat.cast_sum]
      exact_mod_cast (by omega : 2*(∑ p ∈ S, N/p) ≤ N*4)

theorem reciprocal_bands (t A : ℕ) (ha : 1 < A) (S : Finset ℕ)
    (hc : (S:Set ℕ).Pairwise Nat.Coprime)
    (hs : ∀ p ∈ S, A < p ∧ p ≤ A^(2^t)) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4*t := by
  induction t generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p h ↦
      (hs p h).1.not_ge (by simpa using (hs p h).2)
    simp [he]
  | succ t ih =>
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ A^(2^t))]
    have h := ih _ (hc.mono (filter_subset _ _)) (fun p hp =>
      ⟨(hs p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    have h' := reciprocal_band (S.filter (fun p => ¬p ≤ A^(2^t))) (A^(2^t))
      (Nat.one_lt_pow (by positivity) ha) (hc.mono (filter_subset _ _)) (by
        intro p hp
        obtain ⟨hu,hl⟩ := mem_filter.mp hp
        rw [← pow_mul,← pow_succ]
        exact ⟨not_le.mp hl,(hs p hu).2⟩)
    push_cast; linarith

end CoprimeSums
