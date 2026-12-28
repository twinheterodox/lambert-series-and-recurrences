module
public import Carries.ReadCut

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical
variable {A : Set ℕ} {m J n p : ℕ}

def qRest (J : ℕ) := ∑' i, q ((i+J)/2)

def testRadius (A : Set ℕ) (p J n : ℕ) (u : Cut) :=
  ρ (p * ∑ i ∈ range J, q (i+1) * number A n (u+↑(i+1:ℕ)))

lemma test_cyl (A p J n) : Cyl n.factorial (testRadius A p J n) := by
  intro u v h
  simp only [testRadius,fun i => number_cyl A n (h.add i)]

lemma rho_one (x) : ρ x ≤ 1 :=
  (AddCircle.norm_le_half_period 1 one_ne_zero).trans (by norm_num)

lemma initial_count (hm : 0 < m) (hu : (m:Cut) ∉ late A n) :
    number A n m = count A m := by
  have h : (m:Cut) ∉ late A m := by
    rintro ⟨d,⟨_,hd⟩,h⟩
    exact h.not_ge (Nat.le_of_dvd hm ((hits_nat hd.choose m).mp hd))
  rw [number_fixed hu,← number_fixed h,number_nat A hm]

lemma tail_segment (A : Set ℕ) (h : J ≤ m)
    (ht : ∀ i, J ≤ i → i < m → (↑(m+(i+1):ℕ):Cut) ∉ rare A i) :
    |segment A m m - segment A m J| ≤ qRest J := by
  let f := fun i : ℕ => q (i+1) * count A (m+(i+1))
  have he : segment A m m - segment A m J = ∑ k ∈ range (m-J), f (J+k) := by
    change ∑ i ∈ range m, f i - ∑ i ∈ range J, f i = _
    have hv := sum_range_add f J (m-J)
    rw [Nat.add_sub_of_le h] at hv
    rw [hv,add_sub_cancel_left]
  rw [he,abs_of_nonneg (sum_nonneg fun _ _ => mul_nonneg (q_pos _).le (Nat.cast_nonneg _))]
  apply le_trans _ (((summable_nat_add_iff J).mpr (double_series q_sum.summable)).sum_le_tsum
    (range (m-J)) fun _ _ => (q_pos _).le)
  refine sum_le_sum fun k hk => ?_
  have hh := mem_range.mp hk
  rw [Nat.add_comm k J]
  apply q_half
  by_contra! hu
  apply ht (J+k) (by omega) (by omega)
  exact Set.mem_iUnion.mpr ⟨m+(J+k+1),hu.trans_eq (number_nat A (by omega : 0 < m+(J+k+1))).symm⟩

lemma good_cut (hp : ∀ d ∈ A, 0 < d) {z : ℤ} (hz : (p:ℝ)*x A = z)
    (h : J ≤ m) (hb : cutError m ≤ q J)
    (hi : ∀ i, i < J → (↑(m+(i+1):ℕ):Cut) ∉ late A n)
    (ht : ∀ i, J ≤ i → i < m → (↑(m+(i+1):ℕ):Cut) ∉ rare A i) :
    testRadius A p J n m ≤ p*(q J + qRest J) := by
  have he : testRadius A p J n m = ρ (p*segment A m J) := by
    unfold testRadius segment
    congr 2
    refine sum_congr rfl fun i hh => ?_
    rw [← Nat.cast_add,initial_count (by omega) (hi i (mem_range.mp hh))]
  rw [he,show (p:ℝ)*segment A m J =
    p*segment A m m - p*(segment A m m-segment A m J) by ring]
  apply (rho_sub _ _).trans
  rw [mul_add _ (q J)]
  refine add_le_add ((rational_error hp hz m).trans (mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg _))) ((rho_abs _).trans ?_)
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (tail_segment A h ht) (Nat.cast_nonneg _)

end Carries
