module
public import Carries.CircleMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

lemma mean_sub (X : ℕ) (f g : ℕ → ℝ) :
    mean X (fun m => f m - g m) = mean X f - mean X g := by
  rw [mean,sum_sub_distrib,sub_div]; rfl

lemma radius_add {y z : ℝ} (m) : phaseRadius (y+z) m ≤ phaseRadius y m + phaseRadius z m := by
  simp only [phaseRadius,mul_add]; exact rho_add _ _

namespace Family
variable {Z : Cut → Phase} {E : Set ℕ} (a : Family Z E)

def bill (i : ℕ) := ∑' k, a.budget (k+i)

lemma bill_zero : Tendsto a.bill atTop (𝓝 0) := tendsto_sum_nat_add a.budget

lemma step_count (m n) : sums (a.S (n+1)) m = sums (a.S n) m + sums (a.T n) m := by
  simp only [a.step,sums,atPos,sum_union (a.layer n).disj]

lemma partial_bound (X i k) :
    mean X (fun m => cost (sums (a.S (k+i)) m - sums (a.S i) m)) ≤
      ∑ j ∈ range k, a.budget (j+i) := by
  induction k with
  | zero => simp [mean]
  | succ k ih =>
    rw [Nat.succ_add,sum_range_succ]
    refine le_trans (b := mean X (fun m => cost (sums (a.S (k+i)) m - sums (a.S i) m)
      + cost (sums (a.T (k+i)) m))) ?_ ?_
    · exact mean_mono fun m _ => by rw [a.step_count,add_sub_right_comm]; exact cost_add _ _
    rw [mean_add]; exact add_le_add ih (a.ordinary _ _)

lemma finite_gap {X} (hx : 0 < X) (i k : ℕ) :
    mean X (phaseRadius (value (a.S (k+i))-value (a.S i))) ≤ 3*a.bill i + residue X := by
  have h : a.S i ⊆ a.S (k+i) := a.tower.grow (Nat.le_add_left _ _)
  have he : value (a.S (k+i))-value (a.S i) = value (a.S (k+i) \ a.S i) :=
    (eq_sub_iff_add_eq.mpr (sum_sdiff h)).symm
  have hs (n) : sums (a.S (k+i) \ a.S i) n = sums (a.S (k+i)) n - sums (a.S i) n :=
    eq_sub_iff_add_eq.mpr (sum_sdiff h)
  rw [he]
  refine (rho_read (fun d hd => a.positive _ d (mem_sdiff.mp hd).1) hx).trans ?_
  simp only [hs]
  exact add_le_add (mul_le_mul_of_nonneg_left ((a.partial_bound _ i k).trans
    (((summable_nat_add_iff i).mpr a.budgets).sum_le_tsum _ (fun _ _ => a.budget_nonneg _)))
    (by norm_num)) le_rfl

lemma ordinary_gap {X} (hx : 0 < X) (i : ℕ) :
    mean X (phaseRadius (x a.A - value (a.S i))) ≤ 3*a.bill i + residue X + 4*q X := by
  obtain ⟨k,hk⟩ := (a.strict.tendsto_atTop.eventually (eventually_gt_atTop (2*X))).exists
  have hp := hk.trans_le (a.strict.monotone (Nat.le_add_right k i))
  let z := x a.A - value (a.S (k+i))
  have hz : 0 ≤ z := sub_nonneg.mpr (a.tower.lower _).le
  have hb (m : ℕ) (hm : m < X) : phaseRadius z m ≤ 4*q X := by
    have hh : z ≤ 4*q (m+1+X) := (sub_le_iff_le_add'.mpr (a.tower.upper _)).trans
      (mul_le_mul_of_nonneg_left (q_le (by omega)) (by norm_num))
    refine (rho_abs _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by positivity) hz)]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(m+1))).trans_eq
    rw [mul_left_comm,q_shift]
  rw [show x a.A - value (a.S i) = value (a.S (k+i)) - value (a.S i) + z by unfold z; ring]
  refine le_trans (b := mean X (fun m => phaseRadius (value (a.S (k+i)) - value (a.S i)) m +
    4*q X)) (mean_mono fun m hm => (radius_add _).trans (add_le_add le_rfl (hb m hm))) ?_
  rw [mean_add,mean_const hx]; exact add_le_add (a.finite_gap hx i k) le_rfl

end Family

end Carries
