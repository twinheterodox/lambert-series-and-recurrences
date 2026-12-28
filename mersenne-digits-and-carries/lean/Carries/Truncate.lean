module
public import Carries.PrimeMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {d N X m : ℕ}

theorem q_add (m n : ℕ) : q (m+n) = q m * q n := pow_add _ _ _
theorem q_cancel (m : ℕ) : 2^m * q m = 1 := by rw [q_eq]; field_simp
theorem q_shift (m j : ℕ) : 2^m * q (m+j) = q j := by
  rw [q_add, ← mul_assoc, q_cancel,one_mul]

def truncVal (f : ℕ → ℝ) (N : ℕ) := ∑ i ∈ range N, q (i+1)*f i
def rest (d N : ℕ) := q (N - N%d) * weight d

theorem residual (hd : 0 < d) (N : ℕ) :
    weight d = truncVal (test d) N + rest d N := by
  induction N with
  | zero => simp [truncVal,rest,q]
  | succ N ih =>
    have he : (N+1)%d = (N%d+1)%d := (Nat.mod_add_mod _ _ _).symm
    have h1 := Nat.mod_lt N hd
    have h2 := Nat.mod_le N d
    rw [truncVal,sum_range_succ,add_assoc]
    refine ih.trans (congrArg (truncVal (test d) N + ·) ?_)
    unfold rest test
    by_cases h : N%d + 1 = d
    · rw [h,Nat.mod_self] at he
      rw [he, Nat.sub_zero,ite_eq_left (Nat.dvd_of_mod_eq_zero he),
        show N+1 = (N-N%d)+d by omega,q_add,weight,q_eq d]
      have hp : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) hd.ne'
      field_simp
      ring
    rw [Nat.mod_eq_of_lt (show N%d+1 < d by omega)] at he
    have hh : ¬d ∣ N+1 := fun h' => by have := Nat.mod_eq_zero_of_dvd h'; omega
    rw [ite_eq_right hh, mul_zero,zero_add,he,Nat.add_sub_add_right]

theorem rest_bounds (hd : 0 < d) (N : ℕ) :
    0 ≤ rest d N ∧ rest d N ≤ 2*q N := by
  refine ⟨mul_nonneg (q_pos _).le (weight_nonneg _),?_⟩
  have h := Nat.mod_lt N hd
  unfold rest
  apply (mul_le_mul_of_nonneg_left (weight_le d) (q_pos _).le).trans
  rw [mul_left_comm,← q_add]
  exact mul_le_mul_of_nonneg_left (q_le (by omega)) (by norm_num)

def sums (s : Finset ℕ) (i : ℕ) := atPos s (i+1)

theorem read_values (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) (N) :
    value s = truncVal (sums s) N + ∑ d ∈ s, rest d N := by
  rw [value,sum_congr rfl (fun d hd => residual (hs d hd) N),sum_add_distrib]
  congr 1
  unfold truncVal
  rw [sum_comm]
  simp only [sums,atPos,mul_sum,test]

theorem rest_total (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) (N) :
    ∑ d ∈ s, rest d N ≤ (2*(N:ℝ) + 4) * q N := by
  let t := s.filter (· < N)
  have hc : t.card ≤ N := (card_le_card (show t ⊆ range N from fun _ h =>
    mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range N)
  have ht : value s ≤ value t + 4 * q N := by
    rw [← finite_value s]
    exact tail_bound (fun _ hd h => mem_filter.mpr ⟨h,mem_range.mp hd⟩)
  have hn : value t ≤ truncVal (sums s) N + N*(2*q N) := by
    rw [read_values t (fun _ hd => hs _ (mem_filter.mp hd).1) N]
    apply add_le_add
    · apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => by split <;> norm_num)) (q_pos _).le
    apply le_trans (sum_le_sum (s := t)
      (fun _ hd => (rest_bounds (hs _ (mem_filter.mp hd).1) N).2))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (mul_nonneg (by norm_num) (q_pos _).le)
  linarith [read_values s hs N]

theorem shifted_rest (s : Finset ℕ) (hs : ∀ d ∈ s, 0 < d) (hm : m ≤ X) :
    2^m * (∑ d ∈ s, rest d (3*X)) ≤ (6*(X:ℝ)+4)*q X := by
  apply (mul_le_mul_of_nonneg_left (rest_total s hs _) (by positivity : 0 ≤ (2:ℝ)^m)).trans
  rw [mul_left_comm]
  push_cast
  rw [show (2:ℝ)*(3*X)+4 = 6*X+4 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (q_le (show m+X ≤ 3*X by omega)) (by positivity)).trans_eq
    (q_shift m X)

end Carries
