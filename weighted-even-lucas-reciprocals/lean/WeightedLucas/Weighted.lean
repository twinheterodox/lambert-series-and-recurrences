module

public import WeightedLucas.Functional
public import LambertAlgebraic.Weighted

@[expose] public section
noncomputable section
namespace WeightedLucas
open Polynomial QCatalan.Generic Finset
variable {z : ℂ} {K a : ℕ}

open LambertAlgebraic (node_lt inv_small weight weight_cancel weight_bound Regular Bounded)

def normalized (hz : 1 < ‖z‖) : ℕ → {L : ℂ[X] →ₗ[ℂ] ℂ // Regular L}
  | 0 => ⟨LpolyLinear z,all_bounded hz⟩
  | k+1 =>
    let L := normalized hz k
    let h := node_lt hz (2*(k+1)) (by omega)
    ⟨weight L.val L.property (z⁻¹^(2*(k+1))) h, fun P ↦
      ⟨_,weight_bound L.property h (L.property P).choose_spec⟩⟩

def W (hz : 1 < ‖z‖) (K : ℕ) := (normalized hz K).val

theorem W_zero (hz : 1 < ‖z‖) : W hz 0 = LpolyLinear z := by rw [W,normalized]

theorem W_step (hz : 1 < ‖z‖) (k : ℕ) (P : ℂ[X]) :
    W hz (k+1) P = ∑' l : ℕ, (z⁻¹^(2*(k+1)))^l * W hz k (X^l*P) := by
  rw [W,normalized];rfl

theorem W_cancel (hz : 1 < ‖z‖) (k : ℕ) (P : ℂ[X]) :
    W hz (k+1) ((1-C (z⁻¹^(2*(k+1)))*X)*P) = W hz k P := by
  rw [W,normalized]
  exact weight_cancel _ (normalized hz k).property _ (node_lt hz (2*(k+1)) (by omega)) P

theorem W_bound (hz : 1 < ‖z‖) (K : ℕ) {P : ℂ[X]} {c : ℝ}
    (hc : Bounded (LpolyLinear z) P c) :
    Bounded (W hz K) P (c * ((1-‖z⁻¹‖)⁻¹)^K) := by
  induction K with
  | zero => simpa only [W_zero,pow_zero,mul_one] using hc
  | succ k ih =>
    have ht := inv_small hz
    have hp := node_lt hz (2*(k+1)) (by omega)
    have hl : ‖z⁻¹^(2*(k+1))‖ ≤ ‖z⁻¹‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) ht.le (by omega)
    have h := weight_bound (normalized hz k).property hp ih
    intro l
    rw [W,normalized]
    refine (h l).trans ?_
    rw [pow_succ ((1-‖z⁻¹‖)⁻¹),← mul_assoc,← div_eq_mul_inv]
    have hc' := (norm_nonneg _).trans (hc 0)
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

def factor (z : ℂ) (j : ℕ) : ℂ[X] := 1-C (z⁻¹^(2*j))*X

def D (z : ℂ) (K : ℕ) := ∏ j ∈ Icc 1 K, factor z j

def omitFactor (z : ℂ) (K a : ℕ) := ∏ j ∈ (Icc 1 K).erase a, factor z j

theorem W_D (hz : 1 < ‖z‖) (K : ℕ) (P : ℂ[X]) :
    W hz K (D z K * P) = LpolyLinear z P := by
  induction K with
  | zero => simp [W_zero,D]
  | succ k ih =>
    rw [D,prod_Icc_succ_top (by omega),mul_comm _ (factor ..),mul_assoc,factor,W_cancel]
    exact ih

theorem W_omit (hz : 1 < ‖z‖) (ha : a ∈ Icc 1 K) (P : ℂ[X]) :
    W hz K (omitFactor z K a * P) =
      ∑' l : ℕ, (z⁻¹^(2*a))^l * LpolyLinear z (X^l*P) := by
  induction K with
  | zero => simp at ha
  | succ k ih =>
    rw [mem_Icc] at ha
    rcases eq_or_lt_of_le ha.2 with he|he
    · subst a
      have he : omitFactor z (k+1) (k+1) = D z k := by
        unfold omitFactor D
        congr 1
        ext i; simp
      rw [he,W_step]
      refine tsum_congr fun l ↦ ?_
      rw [mul_left_comm (X^l),W_D]
    · have he' : omitFactor z (k+1) a = factor z (k+1) * omitFactor z k a := by
        have hi : (Icc 1 (k+1)).erase a = insert (k+1) ((Icc 1 k).erase a) := by
          ext i;simp;omega
        rw [omitFactor,hi,prod_insert (by simp),omitFactor]
      rw [he',mul_assoc,factor,W_cancel]
      exact ih (mem_Icc.mpr (by omega))

end WeightedLucas
