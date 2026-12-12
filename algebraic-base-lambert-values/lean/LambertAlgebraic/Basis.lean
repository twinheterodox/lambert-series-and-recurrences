module

public import LambertAlgebraic.Euler

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open QZeta3 Polynomial Finset

/- Adapted to complex nodes from AnalyticDeterminant.lean in the
Apache-2.0 Lean package of uplift-universal-inc/qzeta_3-irrationality. -/
/-- The monic basis with three repeated roots at each successive node. -/
noncomputable def tripleRootPoly (q : ℂ) (j : ℕ) : ℂ[X] :=
  ∏ t ∈ Icc 1 j, (Polynomial.X - Polynomial.C (q ^ ((t + 2) / 3)))

theorem tripleRootPoly_monic (q : ℂ) (j : ℕ) : (tripleRootPoly q j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem tripleRootPoly_natDegree (q : ℂ) (j : ℕ) :
    (tripleRootPoly q j).natDegree = j := by
  unfold tripleRootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _,
    Finset.sum_congr rfl fun t _ => Polynomial.natDegree_X_sub_C _]
  simp

theorem tripleRootPoly_succ (q : ℂ) (j : ℕ) :
    tripleRootPoly q (j + 1) = tripleRootPoly q j *
      (X - C (q ^ ((j + 3) / 3))) := by
  unfold tripleRootPoly
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem tripleRootPoly_dvd (q : ℂ) {a b : ℕ} (hab : a ≤ b) :
    tripleRootPoly q a ∣ tripleRootPoly q b := by
  induction b, hab using Nat.le_induction with
  | base => exact dvd_refl _
  | succ b hab ih =>
    rw [tripleRootPoly_succ]
    exact dvd_mul_of_dvd_left ih _

/-- Each completed block contributes precisely a triple root. -/
theorem tripleRootPoly_block (q : ℂ) (n : ℕ) :
    tripleRootPoly q (3 * (n + 1)) =
      tripleRootPoly q (3 * n) * (X - C (q ^ (n + 1))) ^ 3 := by
  rw [show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega]
  rw [tripleRootPoly_succ, tripleRootPoly_succ, tripleRootPoly_succ]
  have h₁ : (3 * n + 3) / 3 = n + 1 := by omega
  have h₂ : (3 * n + 1 + 3) / 3 = n + 1 := by omega
  have h₃ : (3 * n + 1 + 1 + 3) / 3 = n + 1 := by omega
  rw [h₁, h₂, h₃]
  ring

theorem tripleRoot_dvd (q : ℂ) {m j : ℕ} (hm : 1 ≤ m) (hj : 3 * m ≤ j) :
    (X - C (q ^ m)) ^ 3 ∣ tripleRootPoly q j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  apply dvd_trans _ (tripleRootPoly_dvd q hj)
  rw [tripleRootPoly_block]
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

theorem Major.basis (hz : 1 < ‖z‖) (h : Major z m P c) {i : ℕ} (hi : i/3 ≤ m) :
    Major z m (tripleRootPoly z⁻¹ i * P) (c * rowWeight z i) := by
  induction i with
  | zero => simpa [rowWeight,tripleRootPoly,aj] using h
  | succ i ih =>
    have ht := (ih (by omega)).step hz (j := (i+3)/3) (by omega)
    rw [tripleRootPoly_succ,mul_comm _ (X-_),mul_assoc]
    convert ht using 1
    rw [rowWeight,rowWeight,aj,aj,sum_Icc_succ_top (by omega),pow_add,pow_succ]
    ring

end LambertAlgebraic
