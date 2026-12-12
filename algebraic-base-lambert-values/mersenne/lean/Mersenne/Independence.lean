module

public import Mersenne.Coefficients
public import Mersenne.Theorem

@[expose] public section
noncomputable section
namespace Mersenne
open IntermediateField Polynomial QZeta3.Mix
open scoped ComplexConjugate

theorem relation (z : ℂ) (hi : IsIntegral ℤ z) (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → w ≠ conj z → ‖w‖ ≤ 1)
    {A B C D : ℂ} (hA : A ∈ ℚ⟮z⟯) (hB : B ∈ ℚ⟮z⟯) (hC : C ∈ ℚ⟮z⟯) (hD : D ∈ ℚ⟮z⟯)
    (h : D + A*M z 1 + B*M z 2 + C*M z 3 = 0) :
    D = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨u,v,w,d,hd,hu,hv,hw⟩ := common_scale hi hA hB hC
  let _ : Weights := ⟨u,v,w⟩
  have hzero : ¬Active z := by
    intro ha
    apply exclusion z ha hi hz hc
    have he : Z z = -(d:ℂ)*(2*D) := by
      rw [expansion hz]
      change aeval z u * _ + aeval z v * _ + aeval z w * _ = _
      rw [hu,hv,hw]
      linear_combination 2*(d:ℂ)*h
    rw [he]
    exact mul_mem (neg_mem (intCast_mem _ _)) (mul_mem (by norm_num) hD)
  change ¬ (aeval z u ≠ 0 ∨ aeval z v ≠ 0 ∨ aeval z w ≠ 0) at hzero
  rw [hu,hv,hw] at hzero
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [not_or,not_not,mul_eq_zero,hn,false_or] at hzero
  have ec := hzero.2.2
  have eb : B = 0 := by linear_combination hzero.2.1 / 2 + 3 * ec / 2
  have ea : A = 0 := by linear_combination hzero.1 / 2 + eb - ec
  exact ⟨by simpa [ea,eb,ec] using h,ea,eb,ec⟩

theorem field_independent (z : ℂ) (hi : IsIntegral ℤ z) (hz : 1 < ‖z‖)
    (hc : ∀ w : ℂ, IsConjRoot ℚ z w → w ≠ z → w ≠ conj z → ‖w‖ ≤ 1) :
    LinearIndependent ℚ⟮z⟯ (values z) := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  rw [Fin.sum_univ_four] at h
  change (g 0 : ℂ) * 1 + (g 1 : ℂ)*M z 1 + (g 2 : ℂ)*M z 2 + (g 3 : ℂ)*M z 3 = 0 at h
  rw [mul_one] at h
  obtain ⟨h0,h1,h2,h3⟩ := relation z hi hz hc (g 1).property (g 2).property
    (g 3).property (g 0).property h
  apply Subtype.ext
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end Mersenne
