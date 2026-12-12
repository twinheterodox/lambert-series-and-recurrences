module

public import Mersenne.Decay
public import LambertAlgebraic.Circle

@[expose] public section
noncomputable section
namespace Mersenne
open Polynomial Finset QZeta3.Mix
open LambertAlgebraic (inv_small norm_base Bounded gap gap_ge)
set_option linter.concreteInstances false
variable [Weights] {z : ℂ} {K k : ℕ} {r : ℝ}

theorem linear_bound (hz : 1 < ‖z‖) (hk : k ≤ 2*K) :
    ‖nrm z K * mLin z K k‖ ≤ (2*gap ‖z‖)^K * ‖z‖^(3*K^2) :=
  LambertAlgebraic.linear_bound hz hk

theorem amplitude_bounded (r : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ = r → amplitude z ≤ C := by
  have hc (p : ℤ[X]) : Continuous (fun z : ℂ ↦ aeval z p) := by
    simp_rw [← Polynomial.eval_map_algebraMap]
    exact Polynomial.continuous _
  have ht : Continuous amplitude := ((hc Weights.u).norm.add (hc Weights.v).norm).add
    (hc Weights.w).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn ht.continuousOn
  refine ⟨max 0 B,le_max_left ..,fun z hz ↦ ?_⟩
  have h := hB z (by simp [hz])
  rw [Real.norm_of_nonneg (amp_nonneg z)] at h
  exact le_max_of_le_right h

def majorant (r : ℝ) := (amplitude_bounded r).choose * LambertAlgebraic.majorant r

theorem mass_le (hz : 1 < ‖z‖) : mass z ≤ majorant ‖z‖ := by
  have ht := (norm_summable hz).tsum_le_tsum (norm_mu_le hz)
    ((LambertAlgebraic.norm_summable hz).mul_left _)
  rw [tsum_mul_left] at ht
  exact ht.trans (mul_le_mul ((amplitude_bounded ‖z‖).choose_spec.2 z rfl)
    (LambertAlgebraic.mass_le hz) (LambertAlgebraic.mass_nonneg _)
    (amplitude_bounded ‖z‖).choose_spec.1)

theorem z_le (hz : 1 < ‖z‖) : ‖Z z‖ ≤ mass z := by
  exact norm_tsum_le_tsum_norm (norm_summable hz)

theorem moment_change (hz : 1 < ‖z‖) (K k : ℕ) (y : ℂ) :
    nrm z K * (momentPolynomial z K (X^k)).eval y =
      W hz K (X^k) + (y-Z z) * (nrm z K * mLin z K k) := by
  rw [W_poly hz,momentPolynomial_monomial]
  simp only [eval_add,eval_mul,eval_C,eval_X];ring

theorem W_power (hz : 1 < ‖z‖) (K k : ℕ) :
    ‖W hz K (X^k)‖ ≤ mass z * ((1-‖z⁻¹‖)⁻¹)^K := by
  have hb : Bounded (LpolyLinear z) 1 (mass z) := by
    intro l
    rw [mul_one,l_monomial]
    exact (norm_summable hz).le_tsum l (fun _ _ ↦ norm_nonneg _)
  simpa only [mul_one] using W_bound hz K hb k

def circleBase (r : ℝ) (y : ℂ) :=
  max 1 (max (2*majorant r + ‖y‖) (max ((1-r⁻¹)⁻¹) (2*gap r)))

theorem circleBase_ge (r : ℝ) (y : ℂ) : 1 ≤ circleBase r y := le_max_left ..

theorem entry_bound (hz : 1 < ‖z‖) (hk : k ≤ 2*K) (y : ℂ) :
    ‖nrm z K * (momentPolynomial z K (X^k)).eval y‖ ≤
      circleBase ‖z‖ y * (circleBase ‖z‖ y^K * ‖z‖^(3*K^2)) := by
  let U := circleBase ‖z‖ y
  have h₀ : (0:ℝ) < U := zero_lt_one.trans_le (circleBase_ge ..)
  have h₁ : 2*majorant ‖z‖ + ‖y‖ ≤ U := le_max_of_le_right (le_max_left ..)
  have h₂ : (1-‖z⁻¹‖)⁻¹ ≤ U := by
    rw [norm_inv]; exact le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have h₃ : 2*gap ‖z‖ ≤ U := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  have ht : ((1-‖z⁻¹‖)⁻¹)^K ≤ U^K * ‖z‖^(3*K^2) :=
    (pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr (inv_small hz).le)) h₂ K).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz.le))
  rw [moment_change hz]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  have hh := gap_ge hz
  calc
    _ ≤ mass z * (U^K * ‖z‖^(3*K^2)) + ‖y-Z z‖ * (U^K * ‖z‖^(3*K^2)) := by
      exact add_le_add ((W_power hz K k).trans (mul_le_mul_of_nonneg_left ht (mass_nonneg z)))
        (mul_le_mul_of_nonneg_left ((linear_bound hz hk).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)))
            (norm_nonneg _))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (show mass z + ‖y-Z z‖ ≤ U by linarith [norm_sub_le y (Z z),z_le hz,mass_le hz])
        (by positivity)

theorem eval_det (z : ℂ) (K : ℕ) (y : ℂ) :
    (Delta z K).eval y = (Matrix.of fun i j : Fin K ↦
      nrm z K * (momentPolynomial z K (X^(i.val+j.val))).eval y).det := by
  let G := fun i : Fin K ↦ (X:ℂ[X])^i.val
  have hd := monic_change G (fun i ↦ monic_X_pow _) (fun i ↦ natDegree_X_pow _)
  have hg := det_normalizedGram z K G (fun i ↦ by simp [G])
  rw [hd,map_one,one_pow,one_mul] at hg
  have he : (evalRingHom y).mapMatrix (normalizedGram z K G) =
      Matrix.of fun i j : Fin K ↦ nrm z K * (momentPolynomial z K (X^(i.val+j.val))).eval y := by
    ext i j
    change (C (nrm z K) * momentPolynomial z K (G i*G j)).eval y = _
    simp [G,pow_add]
  rw [← he,← RingHom.map_det,hg];rfl

theorem fact_bound (K : ℕ) : (K.factorial:ℝ) ≤ 2^(K^2) := by
  exact_mod_cast (K.factorial_le_pow.trans ((Nat.pow_le_pow_left K.lt_two_pow_self.le K).trans_eq
    (by rw [← pow_mul,sq])))

theorem delta_circle (hz : 1 < ‖z‖) (hK : 2 ≤ K) (y : ℂ) :
    ‖(Delta z K).eval y‖ ≤ (2 * (circleBase ‖z‖ y)^2)^(K^2) * ‖z‖^(3*K^3) := by
  let U := circleBase ‖z‖ y
  have hu : 1 ≤ U := circleBase_ge ..
  rw [eval_det]
  have hd : ∀ i j : Fin K, ‖(Matrix.of fun i j : Fin K ↦ nrm z K *
      (momentPolynomial z K (X^(i.val+j.val))).eval y) i j‖ ≤
      (U * (U^K * ‖z‖^(3*K^2))) * 1 * 1 := by
    intro i j
    rw [mul_one,mul_one]
    exact entry_bound hz (by omega : i.val+j.val ≤ 2*K) y
  apply (det_scaled _ (w := fun _ ↦ 1) hd).trans
  rw [prod_const_one,one_pow,mul_one,← mul_assoc U,← pow_succ',mul_pow,← pow_mul,← pow_mul]
  rw [mul_pow 2,← pow_mul,show 3*K^2*K = 3*K^3 by ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (fact_bound K)
    (pow_le_pow_right₀ hu (by nlinarith)) (by positivity) (by positivity)) (by positivity)

end Mersenne
