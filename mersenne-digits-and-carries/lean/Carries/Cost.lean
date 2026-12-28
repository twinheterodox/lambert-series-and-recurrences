module
public import Carries.Definitions
public import Carries.Truncate
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
namespace Carries
open Filter Topology Finset

theorem wrap_add (x y) : wrap (x+y) = wrap x + wrap y := AddCircle.coe_add _ _ _
theorem wrap_sub (x y) : wrap (x-y) = wrap x - wrap y := AddCircle.coe_sub _ _ _
@[simp] theorem wrap_zero : wrap 0 = 0 := rfl
@[simp] theorem wrap_int (x : ℤ) : wrap x = 0 := by
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨x,by simp⟩
@[simp] theorem wrap_nat (x : ℕ) : wrap x = 0 := by
  exact_mod_cast wrap_int (x:ℤ)
@[simp] theorem wrap_fract (x : ℝ) : wrap (Int.fract x) = wrap x := AddCircle.coe_fract x
@[fun_prop] theorem wrap_cont : Continuous wrap := AddCircle.continuous_mk' _

theorem rho_nonneg (x) : 0 ≤ ρ x := norm_nonneg _
theorem rho_abs (x) : ρ x ≤ |x| := by
  unfold ρ wrap
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0
theorem rho_add (x y) : ρ (x+y) ≤ ρ x + ρ y := by
  unfold ρ
  rw [wrap_add]
  exact norm_add_le _ _
theorem rho_sub (x y) : ρ (x-y) ≤ ρ x + ρ y := by
  unfold ρ
  rw [wrap_sub]
  exact norm_sub_le _ _
theorem rho_neg (x) : ρ (-x) = ρ x := by
  simp [ρ,show wrap (-x) = -wrap x by simpa using wrap_sub 0 x]
@[simp] theorem rho_zero : ρ 0 = 0 := by simp [ρ]

lemma q_tail : HasSum (fun j => q (j+1)) 1 := by
  simpa [q,show (2:ℝ)-1 = 1 by norm_num] using (hasSum_nat_add_iff' 1).mpr q_sum

theorem cost_series (x : ℝ) : Summable (fun j => ρ (q (j+1)*x)) := by
  apply Summable.of_nonneg_of_le (fun _ => rho_nonneg _) _ (q_tail.mul_right |x|).summable
  intro j
  exact (rho_abs _).trans_eq (by rw [abs_mul,abs_of_pos (q_pos _)])

lemma cost_has (x : ℝ) : HasSum (fun j => ρ (q (j+1)*x)) (cost x) := (cost_series x).hasSum

theorem cost_nonneg (x) : 0 ≤ cost x := tsum_nonneg fun _ => rho_nonneg _
theorem cost_abs (x) : cost x ≤ |x| := by
  nth_rw 1 [← one_mul |x|]
  exact hasSum_le (fun i => (rho_abs _).trans_eq (by rw [abs_mul,abs_of_pos (q_pos _)]))
    (cost_has x) (q_tail.mul_right |x|)

theorem cost_add (x y) : cost (x+y) ≤ cost x + cost y :=
  hasSum_le (fun i => by rw [mul_add]; exact rho_add _ _) (cost_has _) ((cost_has x).add (cost_has y))

theorem cost_sub (x y) : cost (x-y) ≤ cost x + cost y :=
  hasSum_le (fun i => by rw [mul_sub]; exact rho_sub _ _) (cost_has _) ((cost_has x).add (cost_has y))

@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]

theorem cost_double (x : ℕ) : cost (2*x) = cost x := by
  unfold cost
  rw [(cost_series (2*x)).tsum_eq_zero_add]
  have he (i : ℕ) : q (i+1)*(2*x) = q i*x := by unfold q; rw [pow_succ]; ring
  simp only [he,show q 0 = 1 by simp [q],one_mul,ρ,wrap_nat,norm_zero,zero_add]

theorem cost_power (n : ℕ) : cost (2^n) ≤ 1 := by
  induction n with
  | zero => simpa using cost_abs 1
  | succ n ih =>
    rw [pow_succ',show (2:ℝ)^n = ((2^n:ℕ):ℝ) by norm_cast,cost_double]
    simpa using ih

end Carries
