module
public import Mathlib

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Nat
variable {S : Finset ℕ} {p Q Y A D : ℕ}

theorem factorial_compare (hp : p.Prime) (hy : p ≤ Y) (Q : ℕ) :
    Y * (Q.factorial.factorization p) ≤ 4 * Q * (Y.factorial.factorization p) := by
  have hl : Y/p ≤ Y.factorial.factorization p := by
    have h := (factorization_le_iff_dvd (factorial_ne_zero (p*(Y/p))) (factorial_ne_zero Y)).mpr
      (factorial_dvd_factorial (Nat.mul_div_le Y p)) p
    rw [factorization_factorial_mul hp] at h
    omega
  have h₁ : Y < (Y/p+1)*p := by
    rw [add_mul,one_mul]; exact Nat.lt_div_mul_add hp.pos
  have ht : 1 ≤ Y/p := Nat.div_pos hy hp.pos
  have hx := hp.two_le
  have h₂ : Y ≤ (Y/p)*4*(p-1) := by
    have := Nat.mul_le_mul (by omega : Y/p+1 ≤ Y/p*2) (by omega : p ≤ 2*(p-1))
    linarith
  have h₃ := (Nat.mul_le_mul_left (p-1) (factorization_factorial_le_div_pred hp Q)).trans
    (Nat.mul_div_le _ _)
  calc
    _ ≤ (Y/p)*4*(p-1)*(Q.factorial.factorization p) := Nat.mul_le_mul_right _ h₂
    _ = 4*((p-1)*Q.factorial.factorization p)*(Y/p) := by ring
    _ ≤ _ := by gcongr

theorem small_prod (hv : S ⊆ Icc 1 Q)
    (hp : ∀ q ∈ S, ∀ p ∈ q.primeFactors, p ≤ Y) :
    (∏ q ∈ S, q)^Y ∣ Y.factorial^(4*Q) := by
  have hn (q) (hq : q ∈ S) : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (hv hq)).1
  have hz : (∏ q ∈ S, q) ≠ 0 := prod_ne_zero_iff.mpr hn
  have hd : (∏ q ∈ S, q) ∣ Q.factorial := by
    rw [← prod_Ico_id_eq_factorial,show Ico 1 (Q+1) = Icc 1 Q by ext; simp]
    exact prod_dvd_prod_of_subset _ _ _ hv
  apply (factorization_le_iff_dvd (pow_ne_zero _ hz) (pow_ne_zero _ (factorial_ne_zero _))).mp
  intro p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : (∏ q ∈ S, q).factorization p = 0
  · simp [h]
  have hpr : p.Prime := of_not_not fun hh => h (factorization_eq_zero_of_not_prime _ hh)
  have hpy : p ≤ Y := by
    by_contra! hh
    apply h
    rw [factorization_prod_apply hn]
    exact sum_eq_zero fun q hq => factorization_eq_zero_of_not_dvd
      (fun he => hh.not_ge (hp q hq p (hpr.mem_primeFactors he (hn q hq))))
  exact (Nat.mul_le_mul_left _ ((factorization_le_iff_dvd hz (factorial_ne_zero Q)).mpr hd p)).trans
    (factorial_compare hpr hpy _)

theorem smooth_card (hv : S ⊆ Icc 1 Q) (hb : ∀ q ∈ S, 2^D ≤ q)
    (hp : ∀ q ∈ S, ∀ p ∈ q.primeFactors, p ≤ 2^A) :
    D * #S ≤ A * (4*Q) := by
  have h₁ : (2^D)^#S ≤ ∏ q ∈ S, q := by rw [← prod_const]; exact prod_le_prod hb
  have h₂ := Nat.le_of_dvd (pow_pos (factorial_pos _) _) (small_prod hv hp)
  have h₃ := ((Nat.pow_le_pow_left h₁ (2^A)).trans h₂).trans
    (Nat.pow_le_pow_left (factorial_le_pow _) _)
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul] at h₃
  have h₄ := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp h₃
  rw [← mul_assoc D,← mul_assoc A,mul_right_comm A] at h₄
  exact le_of_mul_le_mul_right h₄ (by positivity)

end Subsum
