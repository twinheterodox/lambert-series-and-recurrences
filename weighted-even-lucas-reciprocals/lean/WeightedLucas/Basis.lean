module

public import WeightedLucas.Euler

@[expose] public section
noncomputable section
namespace WeightedLucas
open QCatalan Polynomial Finset
open LambertAlgebraic (norm_base inv_small)

/- Adapted to complex nodes from AnalyticDeterminant.lean in the
Apache-2.0 Lean package of uplift-universal-inc/qzeta_3-irrationality. -/
/-- The monic basis with two repeated roots at each successive node. -/
noncomputable def doubleRootPoly (q : ℂ) (j : ℕ) : ℂ[X] :=
  ∏ t ∈ Icc 1 j, (Polynomial.X - Polynomial.C (q ^ (2 * ((t + 1) / 2) - 1)))

theorem doubleRootPoly_monic (q : ℂ) (j : ℕ) : (doubleRootPoly q j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem doubleRootPoly_natDegree (q : ℂ) (j : ℕ) :
    (doubleRootPoly q j).natDegree = j := by
  unfold doubleRootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _,
    Finset.sum_congr rfl fun t _ => Polynomial.natDegree_X_sub_C _]
  simp

theorem doubleRootPoly_succ (q : ℂ) (j : ℕ) :
    doubleRootPoly q (j + 1) = doubleRootPoly q j *
      (X - C (q ^ (2 * ((j + 2) / 2) - 1))) := by
  unfold doubleRootPoly
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem doubleRootPoly_dvd (q : ℂ) {a b : ℕ} (hab : a ≤ b) :
    doubleRootPoly q a ∣ doubleRootPoly q b := by
  induction b, hab using Nat.le_induction with
  | base => exact dvd_refl _
  | succ b hab ih =>
    rw [doubleRootPoly_succ]
    exact dvd_mul_of_dvd_left ih _

/-- Each completed block contributes a double root at an odd node. -/
theorem doubleRootPoly_block (q : ℂ) (n : ℕ) :
    doubleRootPoly q (2 * (n + 1)) =
      doubleRootPoly q (2 * n) * (X - C (q ^ (2*n+1))) ^ 2 := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  rw [doubleRootPoly_succ,doubleRootPoly_succ,
    show 2*((2*n+1+2)/2)-1 = 2*n+1 by omega,show 2*((2*n+2)/2)-1 = 2*n+1 by omega]
  ring

theorem doubleRoot_dvd (q : ℂ) {m j : ℕ} (hm : 1 ≤ m) (hj : 2 * m ≤ j) :
    (X - C (q ^ (2*m-1))) ^ 2 ∣ doubleRootPoly q j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  apply dvd_trans _ (doubleRootPoly_dvd q hj)
  rw [doubleRootPoly_block,show 2*(n+1)-1=2*n+1 by omega]
  exact dvd_mul_left _ _

variable {z : ℂ} {m : ℕ} {P : ℂ[X]} {c : ℝ}

def Major (z : ℂ) (m : ℕ) (P : ℂ[X]) (c : ℝ) :=
  ∀ l : ℕ, ‖scaled z m (X^l * P)‖ ≤ c * (‖z⁻¹‖^m)^l

def mass (z : ℂ) := ∑' i, ‖Generic.mu z i‖

theorem mass_nonneg (z : ℂ) : 0 ≤ mass z := tsum_nonneg fun _ ↦ norm_nonneg _

theorem major_one (hz : 1 < ‖z‖) (m : ℕ) : Major z m 1 (mass z) := by
  intro l
  rw [mul_one,scaled_pow,norm_mul,norm_pow,norm_pow]
  exact mul_le_mul_of_nonneg_right
    ((norm_summable hz).le_tsum l (fun _ _ ↦ norm_nonneg _)) (by positivity)

theorem Major.step (hz : 1 < ‖z‖) (h : Major z m P c) {j : ℕ} (hj : j ≤ m+1) :
    Major z m ((X-C (z⁻¹^j)) * P) (c * ((2/‖z⁻¹‖)*‖z⁻¹‖^j)) := by
  intro l
  have h0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (h 0)
  have hr : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (norm_base hz))
  have he : ‖z⁻¹‖^m + ‖z⁻¹‖^j ≤ 2/‖z⁻¹‖ * ‖z⁻¹‖^j := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    have hs := pow_le_pow_of_le_one hr.le (inv_small hz).le hj
    rw [pow_succ] at hs
    nlinarith [mul_le_of_le_one_right (pow_nonneg hr.le j) (inv_small hz).le]
  rw [sub_mul,mul_sub,← mul_assoc,mul_left_comm (X^l) (C _),← Polynomial.smul_eq_C_mul,
    map_sub,map_smul,smul_eq_mul,← pow_succ]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_pow]
  refine (add_le_add (h (l+1)) (mul_le_mul_of_nonneg_left (h l) (by positivity))).trans ?_
  rw [pow_succ]
  refine le_trans (le_of_eq (show _ =
    c * (‖z⁻¹‖^m + ‖z⁻¹‖^j) * (‖z⁻¹‖^m)^l by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h0) (by positivity))

def rowWeight (z : ℂ) (i : ℕ) := (2/‖z⁻¹‖)^i * ‖z⁻¹‖^(aj i)

theorem Major.basis (hz : 1 < ‖z‖) (h : Major z m P c) {i : ℕ} (hi : 2*(i/2) ≤ m) :
    Major z m (doubleRootPoly z⁻¹ i * P) (c * rowWeight z i) := by
  induction i with
  | zero => simpa [rowWeight,doubleRootPoly,aj] using h
  | succ i ih =>
    have ht := (ih (by omega)).step hz (j := 2*((i+2)/2)-1) (by omega)
    rw [doubleRootPoly_succ,mul_comm _ (X-_),mul_assoc]
    convert ht using 1
    rw [rowWeight,rowWeight,aj,aj,sum_Icc_succ_top (by omega),pow_add,pow_succ]
    ring

end WeightedLucas
