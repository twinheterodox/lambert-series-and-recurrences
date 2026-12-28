module
public import Carries.DivTable
public import Carries.EvenWindow

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def proj (D J : ℕ) (f : Cut → ℝ) (u : Cut) :=
  mean D fun i => f (u + J * (i:Cut))

variable {D J L : ℕ} {f g : Cut → ℝ}

lemma Cyl.proj (hf : Cyl D f) (J) : Cyl D (Carries.proj D J f) := by
  intro u v he
  unfold Carries.proj
  congr 1
  exact funext fun _ => hf (he.add _)

lemma proj_shift (hf : Cyl D f) (hd : 0 < D) (J : ℕ) (u w : Cut) :
    proj D J f (u+J*w) = proj D J f u := by
  have hc : Cyl D (fun v => f (u+J*v)) := by
    intro x y he
    apply hf
    intro h
    rw [map_add,map_add,map_mul,map_mul,he h]
  unfold proj mean
  congr 1
  convert hc.sum hd w using 2
  simp only [mul_add,add_assoc]

lemma proj_mean (hf : Integrable f μ) (hd : 0 < D) (J) :
    (∫ u, proj D J f u ∂μ) = ∫ u, f u ∂μ := by
  have hi (i : ℕ) : Integrable (fun u => f (u+J*(i:Cut))) μ :=
    (measurePreserving_add_right μ (J*(i:Cut))).integrable_comp_of_integrable hf
  unfold proj mean
  rw [integral_div,integral_finsetSum _ fun i _ => hi i]
  simp_rw [integral_add_right_eq_self f]
  exact mean_const hd _

lemma proj_win (D J L f) : proj D J (win L f) = win L (proj D J f) := by
  funext u
  unfold proj mean win
  rw [sum_comm,← sum_div]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [add_right_comm]

lemma proj_cross (hf : Cyl D f) (hd : 0 < D) (J) :
    (∫ u, f u * proj D J f u ∂μ) = (∫ u, proj D J f u ^ 2 ∂μ) := by
  have hi : Cyl D (fun u => f u * proj D J f u) := by
    intro u v he
    exact congrArg₂ (· * ·) (hf he) (hf.proj J he)
  rw [← proj_mean (cyl_int hi hd) hd J]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change proj D J (fun v => f v * proj D J f v) u = _
  rw [proj]
  simp_rw [proj_shift hf hd J]
  rw [mean,← sum_mul,mul_div_right_comm,sq]
  rfl

lemma proj_half {A : Set Cut} (ha : Cyl D (digit A)) (hd : 0 < D)
    (hs : ∀ u ∈ A, u+(J:Cut) ∉ A) (u) : 2*proj D J (digit A) u ≤ 1 := by
  have ht := proj_shift ha hd J u 1
  rw [mul_one] at ht
  rw [two_mul]
  conv_lhs => rhs; rw [← ht]
  rw [proj,proj,← mean_add,← mean_const hd 1]
  apply mean_mono
  intro i _
  rw [add_right_comm u (J:Cut)]
  by_cases h : u+J*(i:Cut) ∈ A
  · simp [digit,h,hs _ h]
  simp only [digit,ite_eq_right h,zero_add]
  split <;> norm_num

end Carries
