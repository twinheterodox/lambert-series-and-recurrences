module
public import Carries.HarmonicTransfer

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory

lemma weighted_step {f : ℕ → ℝ} (ha : ∀ m, 0 ≤ f m) (hb : ∀ m, f m ≤ 1) (X) :
    weighted X (fun m => f (m+1)) ≤ weighted X f + 1 := by
  suffices weighted X (fun m => f (m+1)) + (↑(X+1:ℕ):ℝ)⁻¹ * (1-f (X+1)) ≤
      weighted X f + 1 from (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (sub_nonneg.mpr (hb _)))).trans this
  induction X with
  | zero => simp [weighted]; linarith [ha 1]
  | succ X ih =>
    have h : (↑(X+1+1:ℕ):ℝ)⁻¹ ≤ (↑(X+1:ℕ):ℝ)⁻¹ := by gcongr; omega
    unfold weighted at ih ⊢
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)]
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hb (X+1+1)))]

lemma weighted_shift {f : ℕ → ℝ} (ha : ∀ m, 0 ≤ f m) (hb : ∀ m, f m ≤ 1) (X j) :
    weighted X (fun m => f (m+j)) ≤ weighted X f + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [show ∀ m : ℕ, m + (j+1) = (m+1)+j from fun m => by omega]
    have h := weighted_step (f := fun m => f (m+j)) (fun _ => ha _) (fun _ => hb _) X
    push_cast
    linarith

lemma weighted_periodic {d : ℕ} {f : Cut → ℝ} (hd : 0 < d) (hf : Cyl d f)
    (ha : ∀ u, 0 ≤ f u) (hb : ∀ u, f u ≤ 1) (X : ℕ) :
    H X * (∫ u, f u ∂μ) ≤ weighted X (fun m => f m) + d := by
  rw [hf.integral hd,mean,← mul_div_assoc,div_le_iff₀ (by positivity),H_eq,sum_mul]
  have he (m : ℕ) : (m:ℝ)⁻¹ * (∑ i ∈ range d, f i) =
      ∑ i ∈ range d, (m:ℝ)⁻¹ * f ↑(m+i:ℕ) := by
    simp_rw [Nat.cast_add,← mul_sum,hf.sum hd]
  simp_rw [he]
  rw [sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ (weighted X (fun m => f m) + d) ?_)
  · rw [card_range,nsmul_eq_mul,mul_comm]
  intro i hi
  exact (weighted_shift (f := fun m => f m) (fun _ => ha _) (fun _ => hb _) X i).trans
    (by gcongr; exact (mem_range.mp hi).le)

lemma transfer_mean {d : ℕ} {f : Cut → ℝ} (hd : 0 < d) (hf : Cyl d f)
    (ha : ∀ u, 0 ≤ f u) (hb : ∀ u, f u ≤ 1) {B M : ℝ}
    (h : ∀ X : ℕ, 0 < X → weighted X (fun m => f m) ≤ H X * B + M) :
    (∫ u, f u ∂μ) ≤ B := by
  by_contra! hh
  have ht : Tendsto H atTop atTop := tendsto_atTop_mono
    (fun n => (log_add_one_le_harmonic n : Real.log ↑(n+1) ≤ H n))
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨X,hx,ht'⟩ := ((eventually_gt_atTop 0).and (ht.eventually
    (eventually_gt_atTop ((M+d)/((∫ u, f u ∂μ)-B))))).exists
  linarith [(div_lt_iff₀ (sub_pos.mpr hh)).mp ht',h X hx,weighted_periodic hd hf ha hb X]

end Carries
