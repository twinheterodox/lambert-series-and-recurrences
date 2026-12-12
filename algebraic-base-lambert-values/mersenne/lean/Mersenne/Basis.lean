module

public import Mersenne.Euler
public import LambertAlgebraic.Basis

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3 Polynomial Finset
open LambertAlgebraic (norm_base inv_small tripleRootPoly tripleRootPoly_succ
  tripleRootPoly_monic tripleRootPoly_natDegree tripleRoot_dvd)
set_option linter.concreteInstances false

/-- A zero at the origin removes the correction term of the zeroth moment. -/
def basisPoly (q : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | i+1 => X * tripleRootPoly q i

theorem basis_monic (q : ℂ) (i : ℕ) : (basisPoly q i).Monic := by
  cases i with
  | zero => exact monic_one
  | succ i => exact monic_X.mul (tripleRootPoly_monic ..)

theorem basis_degree (q : ℂ) (i : ℕ) : (basisPoly q i).natDegree = i := by
  cases i with
  | zero => simp [basisPoly]
  | succ i => rw [basisPoly,natDegree_X_mul (tripleRootPoly_monic ..).ne_zero,tripleRootPoly_natDegree]

theorem basis_dvd (q : ℂ) {i j : ℕ} (hi : 1 ≤ i) (hj : 3*i ≤ j-1) :
    (X-C (q^i))^3 ∣ basisPoly q j := by
  cases j with
  | zero => omega
  | succ j => exact dvd_mul_of_dvd_right (tripleRoot_dvd q hi (by omega)) _

variable [Mix.Weights]
variable {z : ℂ} {m : ℕ} {P : ℂ[X]} {c : ℝ}

def Major (z : ℂ) (m : ℕ) (P : ℂ[X]) (c : ℝ) :=
  ∀ l : ℕ, ‖scaled z m (X^l * P)‖ ≤ c * (‖z⁻¹‖^m)^l

def mass (z : ℂ) := ∑' i, ‖Mix.mu z i‖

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

theorem Major.shift (hz : 1 < ‖z‖) (h : Major z m P c) {j : ℕ} (hj : j ≤ m+1) :
    Major z m (X * P) (c * ((2/‖z⁻¹‖)*‖z⁻¹‖^j)) := by
  intro l
  rw [← mul_assoc,← pow_succ]
  refine (h (l+1)).trans ?_
  have h0 : 0 ≤ c := by simpa using (norm_nonneg _).trans (h 0)
  have hr : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero (norm_base hz))
  have he : ‖z⁻¹‖^m ≤ 2/‖z⁻¹‖ * ‖z⁻¹‖^j := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,← pow_succ]
    exact (pow_le_pow_of_le_one hr.le (inv_small hz).le hj).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h0) (by positivity)

theorem Major.row (hz : 1 < ‖z‖) (h : Major z m P c) {i : ℕ} (hi : (i-1)/3 ≤ m) :
    Major z m (basisPoly z⁻¹ i * P) (c * rowWeight z i) := by
  cases i with
  | zero => simpa [rowWeight,basisPoly,aj] using h
  | succ i =>
    have ht := (h.basis hz (i := i) (by omega)).shift hz (j := (i+3)/3) (by omega)
    rw [basisPoly,mul_assoc]
    convert ht using 1
    rw [rowWeight,rowWeight,aj,aj,sum_Icc_succ_top (by omega),pow_add,pow_succ]
    ring

end Mersenne
