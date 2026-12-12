module

public import LambertAlgebraic.Tail
public import QZeta3.GenericGram

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open QZeta3.Generic Polynomial Finset
variable {z : ℂ}

/-- Exponential decay on each row will be uniform in all shifts. -/
def Bounded (L : ℂ[X] →ₗ[ℂ] ℂ) (P : ℂ[X]) (c : ℝ) :=
  ∀ l : ℕ, ‖L (X^l * P)‖ ≤ c

theorem l_monomial (z : ℂ) (k : ℕ) :
    LpolyLinear z (X^k) = mu z k := by
  rw [LpolyLinear_apply,Specialization.Lpoly_eq_sum_range z _ (k+1) (by simp)]
  rw [sum_eq_single_of_mem k (by simp)]
  · simp
  · intro i _ hi
    rw [coeff_X_pow,ite_eq_right hi,zero_mul]

theorem sum_formula (L : ℂ[X] →ₗ[ℂ] ℂ) (P : ℂ[X]) (l : ℕ) :
    L (X^l * P) = ∑ i ∈ P.support, P.coeff i * L (X^(i+l)) := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow,mul_sum,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm,← pow_add,add_comm l i,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

theorem l_shift (z : ℂ) (P : ℂ[X]) (l : ℕ) :
    LpolyLinear z (X^l * P) = ∑ i ∈ P.support, P.coeff i * mu z (i+l) := by
  simp_rw [sum_formula,l_monomial]

theorem all_bounded (hz : 1 < ‖z‖) (P : ℂ[X]) : ∃ c, Bounded (LpolyLinear z) P c := by
  let M := ∑' j, ‖mu z j‖
  refine ⟨∑ i ∈ P.support, ‖P.coeff i‖*M,fun l ↦ ?_⟩
  rw [l_shift]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_summable hz).le_tsum (i+l) (fun _ _ ↦ norm_nonneg _))
    (norm_nonneg _)

theorem weight_sum {L : ℂ[X] →ₗ[ℂ] ℂ} {P : ℂ[X]} {c : ℝ} (h : Bounded L P c)
    {r : ℂ} (hr : ‖r‖ < 1) (i : ℕ) :
    Summable (fun l : ℕ ↦ r^l * L (X^(i+l) * P)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_right c)
    (fun l ↦ ?_)
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

def Regular (L : ℂ[X] →ₗ[ℂ] ℂ) := ∀ P, ∃ c, Bounded L P c

def weight (L : ℂ[X] →ₗ[ℂ] ℂ) (h : Regular L) (r : ℂ) (hr : ‖r‖ < 1) :
    ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := ∑' l : ℕ, r^l * L (X^l * P)
  map_add' P Q := by
    have hp := weight_sum (h P).choose_spec hr 0
    have hq := weight_sum (h Q).choose_spec hr 0
    simp only [zero_add] at hp hq
    simp only [mul_add,map_add,hp.tsum_add hq]
  map_smul' a P := by
    simp only [RingHom.id_apply,mul_smul_comm,map_smul,smul_eq_mul]
    rw [← tsum_mul_left]
    exact tsum_congr fun i ↦ mul_left_comm ..

theorem weight_bound {L : ℂ[X] →ₗ[ℂ] ℂ} (h : Regular L) {r : ℂ} (hr : ‖r‖ < 1)
    {P : ℂ[X]} {c : ℝ} (hc : Bounded L P c) :
    Bounded (weight L h r hr) P (c/(1-‖r‖)) := by
  intro i
  change ‖∑' l : ℕ, r^l * L (X^l * (X^i * P))‖ ≤ _
  simp_rw [← mul_assoc,← pow_add,add_comm _ i]
  have hsum := (summable_geometric_of_lt_one (norm_nonneg _) hr).mul_right c
  have he : ∑' l : ℕ, ‖r‖^l * c = c / (1-‖r‖) := by
    rw [tsum_mul_right,tsum_geometric_of_lt_one (norm_nonneg _) hr,div_eq_mul_inv,mul_comm]
  rw [← he]
  have hle (l : ℕ) : ‖r^l * L (X^(i+l)*P)‖ ≤ ‖r‖^l * c := by
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (hc _) (by positivity)
  have ht := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hle hsum)

theorem weight_apply (L : ℂ[X] →ₗ[ℂ] ℂ) (h : Regular L) (r : ℂ) (hr : ‖r‖ < 1)
    (P : ℂ[X]) :
    weight L h r hr P = ∑' l : ℕ, r^l * L (X^l * P) := rfl

theorem weight_cancel (L : ℂ[X] →ₗ[ℂ] ℂ) (h : Regular L) (r : ℂ) (hr : ‖r‖ < 1)
    (P : ℂ[X]) : weight L h r hr ((1-C r*X)*P) = L P := by
  rw [sub_mul,one_mul,mul_assoc,← Polynomial.smul_eq_C_mul,map_sub,map_smul,smul_eq_mul,
    weight_apply,weight_apply]
  have hp := weight_sum (h P).choose_spec hr 0
  simp only [zero_add] at hp
  rw [hp.tsum_eq_zero_add,pow_zero,pow_zero,one_mul,one_mul,← tsum_mul_left]
  suffices (∑' l : ℕ, r^(l+1)*L (X^(l+1)*P)) =
      ∑' l : ℕ, r*(r^l * L (X^l * (X*P))) by rw [this,add_sub_cancel_right]
  exact tsum_congr fun l ↦ by rw [pow_succ' r,pow_succ,← mul_assoc (X^l),mul_assoc]

end LambertAlgebraic
