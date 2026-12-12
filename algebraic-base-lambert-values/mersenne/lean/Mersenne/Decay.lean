module

public import Mersenne.Basis
public import Mersenne.Bridge

@[expose] public section
noncomputable section
namespace Mersenne
set_option linter.concreteInstances false
open LambertAlgebraic (Bounded inv_small)
variable [QZeta3.Mix.Weights]
open QZeta3 Polynomial Finset Matrix
variable {z : ℂ} {K : ℕ}

theorem entries_base (hz : 1 < ‖z‖) (i j : ℕ) :
    Bounded (Mix.LpolyLinear z) (basisPoly z⁻¹ i * basisPoly z⁻¹ j)
      (mass z * rowWeight z j * rowWeight z i) := by
  let m := max ((i-1)/3) ((j-1)/3)
  intro l
  have ht := ((major_one hz m).row hz (le_max_right ((i-1)/3) ((j-1)/3))).row hz
    (le_max_left ((i-1)/3) ((j-1)/3)) (l := l)
  have he (b : ℕ) (hb : b ∈ Icc 1 m) :
      (X-C (z⁻¹^b))^3 ∣ X^l * (basisPoly z⁻¹ i * basisPoly z⁻¹ j) := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp hb
    apply dvd_mul_of_dvd_right
    rcases le_max_iff.mp hl with h|h
    · exact dvd_mul_of_dvd_left (basis_dvd z⁻¹ hp (by omega)) _
    · exact dvd_mul_of_dvd_right (basis_dvd z⁻¹ hp (by omega)) _
  have h0 : 0 < m → (X^l * (basisPoly z⁻¹ i * basisPoly z⁻¹ j)).eval 0 = 0 := by
    intro hm
    cases i <;> cases j <;> simp [basisPoly] <;> simp [m] at hm
  rw [remove_nodes hz m h0 he]
  rw [mul_one] at ht
  have hn (i : ℕ) : 0 ≤ rowWeight z i := by unfold rowWeight;positivity
  exact ht.trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mass_nonneg z) (hn j)) (hn i))
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (inv_small hz).le)))

theorem entries (hz : 1 < ‖z‖) (K i j : ℕ) :
    ‖W hz K (basisPoly z⁻¹ i * basisPoly z⁻¹ j)‖ ≤
      (mass z * ((1-‖z⁻¹‖)⁻¹)^K) * rowWeight z i * rowWeight z j := by
  have h := W_bound hz K (entries_base hz i j) 0
  rw [pow_zero,one_mul] at h
  exact h.trans_eq (by ring)

theorem det_scaled (A : Matrix (Fin K) (Fin K) ℂ) {c : ℝ} {w : Fin K → ℝ}
    (h : ∀ i j, ‖A i j‖ ≤ c * w i * w j) :
    ‖A.det‖ ≤ (K.factorial:ℝ) * (c^K * (∏ i, w i)^2) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le ..).trans ?_
  have he (σ : Equiv.Perm (Fin K)) : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin K), c^K * (∏ i, w i)^2 := by
      refine sum_le_sum fun σ _ ↦ ?_
      rw [norm_mul,he,one_mul,norm_prod]
      refine (prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ h (σ i) i)).trans_eq ?_
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
        Equiv.prod_comp σ w]
      ring
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]

theorem raw_bound (hz : 1 < ‖z‖) (K : ℕ) :
    ‖(Mix.Delta z K).eval (Z z)‖ ≤
      (K.factorial:ℝ) * ((mass z * ((1-‖z⁻¹‖)⁻¹)^K)^K *
        ((2/‖z⁻¹‖)^(2*∑ j ∈ range K, j) * ‖z⁻¹‖^(bK K))) := by
  let B := fun i : Fin K ↦ basisPoly z⁻¹ i.val
  have hm (i : Fin K) : (B i).Monic := basis_monic ..
  have hd (i : Fin K) : (B i).natDegree = i.val := basis_degree ..
  rw [← gram_det hz B (fun i ↦ (hd i).trans_lt i.isLt) (monic_change B hm hd)]
  refine (det_scaled (gram hz B) (w := fun i ↦ rowWeight z i.val)
    (fun i j ↦ entries hz K i.val j.val)).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ j)]
  simp only [rowWeight,prod_mul_distrib,prod_pow_eq_pow_sum,mul_pow,← pow_mul,bK]
  rw [← Fin.sum_univ_eq_sum_range aj,mul_comm 2,mul_comm 2]

end Mersenne
