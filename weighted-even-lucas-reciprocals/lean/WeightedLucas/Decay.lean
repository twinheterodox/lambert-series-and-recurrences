module

public import WeightedLucas.Basis
public import WeightedLucas.Bridge
public import LambertAlgebraic.Decay

@[expose] public section
noncomputable section
namespace WeightedLucas
open QCatalan Polynomial Finset Matrix
open LambertAlgebraic (Bounded inv_small det_scaled)
variable {z : ℂ} {K : ℕ}

theorem entries_base (hz : 1 < ‖z‖) (i j : ℕ) :
    Bounded (Generic.LpolyLinear z) (doubleRootPoly z⁻¹ i * doubleRootPoly z⁻¹ j)
      (mass z * rowWeight z j * rowWeight z i) := by
  let m := max (i/2) (j/2)
  intro l
  have ht := ((major_one hz (2*m)).basis hz (i := j) (by unfold m;omega)).basis hz
    (i := i) (by unfold m;omega) (l := l)
  have he (b : ℕ) (hb : b ∈ Icc 1 m) :
      (X-C (z⁻¹^(2*b-1)))^2 ∣ X^l * (doubleRootPoly z⁻¹ i * doubleRootPoly z⁻¹ j) := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp hb
    apply dvd_mul_of_dvd_right
    rcases le_max_iff.mp hl with h|h
    · exact dvd_mul_of_dvd_left (doubleRoot_dvd z⁻¹ hp (by omega)) _
    · exact dvd_mul_of_dvd_right (doubleRoot_dvd z⁻¹ hp (by omega)) _
  rw [remove_nodes hz m he]
  rw [mul_one] at ht
  have hn (i : ℕ) : 0 ≤ rowWeight z i := by unfold rowWeight;positivity
  exact ht.trans (mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (mass_nonneg z) (hn j)) (hn i))
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (inv_small hz).le)))

theorem entries (hz : 1 < ‖z‖) (K i j : ℕ) :
    ‖W hz K (doubleRootPoly z⁻¹ i * doubleRootPoly z⁻¹ j)‖ ≤
      (mass z * ((1-‖z⁻¹‖)⁻¹)^K) * rowWeight z i * rowWeight z j := by
  have h := W_bound hz K (entries_base hz i j) 0
  rw [pow_zero,one_mul] at h
  exact h.trans_eq (by ring)

theorem raw_bound (hz : 1 < ‖z‖) (K : ℕ) :
    ‖(Generic.Delta z K).eval (Z z)‖ ≤
      (K.factorial:ℝ) * ((mass z * ((1-‖z⁻¹‖)⁻¹)^K)^K *
        ((2/‖z⁻¹‖)^(2*∑ j ∈ range K, j) * ‖z⁻¹‖^(bK K))) := by
  let B := fun i : Fin K ↦ doubleRootPoly z⁻¹ i.val
  have hm (i : Fin K) : (B i).Monic := doubleRootPoly_monic ..
  have hd (i : Fin K) : (B i).natDegree = i.val := doubleRootPoly_natDegree ..
  rw [← gram_det hz B (fun i ↦ (hd i).trans_lt i.isLt) (monic_change B hm hd)]
  refine (det_scaled (gram hz B) (w := fun i ↦ rowWeight z i.val)
    (fun i j ↦ entries hz K i.val j.val)).trans_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ j)]
  simp only [rowWeight,prod_mul_distrib,prod_pow_eq_pow_sum,mul_pow,← pow_mul,bK]
  rw [← Fin.sum_univ_eq_sum_range aj,mul_comm 2,mul_comm 2]

end WeightedLucas
