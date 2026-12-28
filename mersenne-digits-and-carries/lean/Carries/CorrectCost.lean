module
public import Carries.Approximate

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory

variable {P C j d : ℕ} {x y r : ℝ} {f g : Cut → Phase}

theorem cost_tail (hc : (C:ℝ) ≤ 2^P) :
    ∑' j : ℕ, ρ (q (j+P+1)*C) ≤ 1 := by
  refine hasSum_le ?_ ((summable_nat_add_iff P).mpr (cost_series C)).hasSum q_tail
  intro i
  refine (rho_abs _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (q_pos _).le (Nat.cast_nonneg _)),
    show i+P+1 = i+1+P by omega,q_add,mul_assoc]
  have he : q P*C ≤ 1 := (mul_le_mul_of_nonneg_left hc (q_pos _).le).trans_eq
    ((mul_comm _ _).trans (q_cancel _))
  exact mul_le_of_le_one_right (q_pos _).le he

theorem wrap_pow_fract (n : ℕ) (x : ℝ) :
    wrap (2^n*Int.fract x) = wrap (2^n*x) := by
  have he : 2^n*Int.fract x = 2^n*x - (((2:ℤ)^n*⌊x⌋:ℤ):ℝ) := by
    push_cast; rw [Int.fract,mul_sub]
  rw [he,wrap_sub,wrap_int,sub_zero]

theorem cost_part (hc : (C:ℝ) = (2^P-1)*Int.fract x) (hj : j < P) :
    ρ (q (j+1)*C) ≤ ρ (2^(P-1-j)*x)+q (j+1) := by
  have hq : q (j+1)*2^P = 2^(P-1-j) := by
    rw [q_eq,one_div,inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_add,
      show j+1+(P-1-j) = P by omega]
  rw [hc,← mul_assoc,mul_sub,hq,mul_one,sub_mul]
  refine (rho_sub _ _).trans (add_le_add ?_ ?_)
  · simp only [ρ,wrap_pow_fract,le_refl]
  exact (rho_abs _).trans ((abs_of_nonneg (mul_nonneg (q_pos _).le
    (Int.fract_nonneg _))).le.trans
      (mul_le_of_le_one_right (q_pos _).le (Int.fract_lt_one x).le))

theorem cost_bound (hc : (C:ℝ) = (2^P-1)*Int.fract x) (hk : (C:ℝ) ≤ 2^P) :
    cost C ≤ (∑ i ∈ range P, ρ (2^i*x))+2 := by
  rw [cost, ← (cost_series C).sum_add_tsum_nat_add P]
  have he := sum_le_sum (s := range P) fun _ hj => cost_part hc (mem_range.mp hj)
  rw [sum_add_distrib,sum_range_reflect (fun i => ρ (2^i*x))] at he
  have hb := q_tail.summable.sum_le_tsum (range P) (fun _ _ => (q_pos _).le)
  rw [q_tail.tsum_eq] at hb
  exact (add_le_add he (cost_tail hk)).trans (by linarith)

def gap (f g : Cut → Phase) := ∫ u, ‖f u - g u‖ ∂μ

lemma gap_symm (f g) : gap f g = gap g f := by unfold gap; exact integral_congr_ae (Eventually.of_forall fun _ => norm_sub_rev _ _)

theorem Orbit.cost (hf : Orbit d r f) (hg : Orbit P y g) (hp : 0 < P) (hd : d ∣ P)
    (hc : (C:ℝ) = (2^P-1)*Int.fract (r-y)) (hk : (C:ℝ) ≤ 2^P) :
    Carries.cost C ≤ P*gap f g+2 := by
  have hu : Cyl P (fun u => ‖f u-g u‖) := fun _ _ he => by dsimp only; rw [hf.1 (he.mono hp hd),hg.1 he]
  rw [gap,hu.integral hp,mean,mul_div_cancel₀ _ (by positivity)]
  simp only [hf.2,hg.2,← wrap_sub,← mul_sub]
  exact cost_bound hc hk

end Carries
