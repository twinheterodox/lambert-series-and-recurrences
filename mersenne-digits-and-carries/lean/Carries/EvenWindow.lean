module
public import Carries.SecondMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def win (L : ℕ) (f : Cut → ℝ) (u : Cut) : ℝ :=
  ∑ i ∈ range L, f (u + ↑(i+1:ℕ))

variable {A : Set Cut} {D L : ℕ} {C : ℝ} {f : Cut → ℝ}

lemma Cyl.win (hf : Cyl D f) (L) : Cyl D (Carries.win L f) :=
  fun _ _ he => sum_congr rfl fun _ _ => hf (he.add _)

lemma win_mean (hf : Integrable f μ) (L) : (∫ u, win L f u ∂μ) = L * ∫ u, f u ∂μ := by
  unfold win
  have hi (i : ℕ) : Integrable (fun u => f (u + ↑(i+1:ℕ))) μ :=
    (measurePreserving_add_right μ (↑(i+1:ℕ):Cut)).integrable_comp_of_integrable hf
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_add_right_eq_self f]
  simp

lemma win_card (L A u) :
    win L (digit A) u = ((range L).filter (fun i => u + ↑(i+1:ℕ) ∈ A)).card := by
  simp [win,digit,sum_boole]

lemma win_visits (B : ℕ) (A : Set Cut) (u : Cut) :
    win (2*B) (digit A) u =
      visits B (fun v => if v ∈ A then B else 0) (u+B) := by
  unfold visits
  rw [Int.Ioc_eq_finset_map,sum_map,show ((B:ℤ) - -(B:ℤ)).toNat = 2*B by omega]
  apply sum_congr rfl
  intro i hi
  change digit A (u + ↑(i+1:ℕ)) =
    if inside (-(B:ℤ)+1+i) (if u+B+↑(-(B:ℤ)+1+i) ∈ A then B else 0) then 1 else 0
  have he : u+B+↑(-(B:ℤ)+1+i) = u + ↑(i+1:ℕ) := by push_cast; ring
  have hj := mem_range.mp hi
  have hy : inside (-(B:ℤ)+1+i) B := by unfold inside; omega
  have hn : ¬ inside (-(B:ℤ)+1+i) 0 := by unfold inside; omega
  rw [he,digit]
  by_cases h : u + ↑(i+1:ℕ) ∈ A
  · simp only [ite_eq_left h,ite_eq_left hy]
  simp only [ite_eq_right h,ite_eq_right hn]

lemma Val.digit (ha : Val D (fun u => u ∈ A)) : Val D (Carries.digit A) := by
  intro u v he
  simp only [Carries.digit,ha he]

lemma VisitBound.win_sq (hc : VisitBound C) (hd : 0 < D)
    (ha : Val D (fun u => u ∈ A)) (hl : Even L) :
    (∫ u, win L (digit A) u ^ 2 ∂μ) ≤ moment C (∫ u, win L (digit A) u ∂μ) := by
  obtain ⟨B,rfl⟩ := even_iff_two_dvd.mp hl
  let h := fun v => if v ∈ A then B else 0
  have hv : Val D h := by
    intro u v he
    simp only [h,ha he]
  have hb : ∀ u, h u ≤ B := by intro u; unfold h; split <;> simp
  simp_rw [win_visits]
  rw [integral_add_right_eq_self (fun u => visits B h u^2) (B:Cut),
    integral_add_right_eq_self (visits B h) (B:Cut)]
  exact hc hd hv hb

end Carries
