module

public import QZeta3.Content

@[expose] public section
namespace Mersenne
open QZeta3 Finset

/-- A separable upper bound for the pole order lost in a determinant entry. -/
def row (K i : ℕ) := (K+1-2*i)^2 / 4 + 1

def loss (K : ℕ) := 2 * ∑ i ∈ range K, row K i

theorem single (K i a : ℕ) :
    2*a*(K+1) ≤ 4*row K i + a^2 + 4*a*i := by
  let x := K+1-2*i
  have hx : K+1 ≤ x+2*i := by unfold x;omega
  have h : 2*a*x ≤ a^2 + x^2 := by nlinarith [sq_nonneg ((a:ℤ)-x)]
  have hr : x^2 ≤ 4*row K i := by unfold x row;omega
  nlinarith [Nat.mul_le_mul_left (2*a) hx]

theorem doubled (K i j a : ℕ) :
    2*(a*K) ≤ 2*(row K i+row K j+a*(i+j)) + a*(a-1) := by
  have h : a^2 = a*(a-1)+a := by
    cases a with
    | zero => simp
    | succ a => simp only [Nat.add_sub_cancel];ring
  nlinarith [single K i a,single K j a]

theorem sum_squares (K : ℕ) :
    6 * (∑ i ∈ range K, (K+1-2*i)^2) ≤ (K+4)^3 := by
  induction K using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more K ih _ =>
    rw [sum_range_succ',sum_range_succ]
    have he (i : ℕ) : K+2+1 - 2*(i+1) = K+1-2*i := by omega
    simp_rw [he]
    have h : (K+1-2*K)^2 ≤ 1 := by
      exact (Nat.pow_le_pow_left (show K+1-2*K ≤ 1 by omega) 2).trans_eq (by norm_num)
    simp only [mul_zero,tsub_zero]
    have hh : (K+4)^3+6+6*(K+2+1)^2+24*K+92 = (K+2+4)^3 := by ring
    omega

theorem loss_upper (K : ℕ) : 12*loss K ≤ (K+4)^3+24*K := by
  have h : 4*(∑ i ∈ range K, row K i) ≤ (∑ i ∈ range K, (K+1-2*i)^2) + 4*K := by
    rw [mul_sum,show 4*K=∑ _i ∈ range K, (4:ℕ) by simp [mul_comm],← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ by unfold row;omega
  unfold loss
  have := sum_squares K
  omega

theorem extraction (K : ℕ) (hk : 2 ≤ K) :
    (5/12:ℝ)*K^3 - 10*K^2 ≤ (K:ℝ)*AK K - loss K := by
  have h : (12:ℝ)*loss K ≤ ((K:ℝ)+4)^3+24*K := by exact_mod_cast loss_upper K
  have ha : (K:ℝ)^2 ≤ 2*AK K := by
    have ht : K^2 ≤ 2*AK K := by
      unfold AK
      rw [mul_add,mul_one,← sq]
      omega
    exact_mod_cast ht
  have hK : (2:ℝ) ≤ K := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (K:ℝ) by positivity)]

end Mersenne
