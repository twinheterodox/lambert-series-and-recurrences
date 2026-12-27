module
public import Patterns.Reading

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
variable {b k R Q m n : ℕ} {u f : ℕ → ℤ} {z : ℤ}

theorem difference (hu : Integral b f Q u) (hk : 0 < k) (hk' : k ≤ R)
    (he : contribution f (m+k) - contribution f (n+k) = z)
    (ho : ∀ j, 0 < j → j ≤ R → j ≠ k → contribution f (m+j) = contribution f (n+j)) :
    (b:ℤ)^k * (u (m+R) - u (n+R)) =
    (b:ℤ)^R * ((b:ℤ)^k * (u m - u n) - Q * z) := by
  have h : (∑ j ∈ range R, (b:ℤ)^(R-1-j) * contribution f (m+j+1)) -
      (∑ j ∈ range R, (b:ℤ)^(R-1-j) * contribution f (n+j+1)) = (b:ℤ)^(R-k) * z := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
    · rw [← mul_sub,show R-1-(k-1) = R-k by omega,show m+(k-1)+1 = m+k by omega,
        show n+(k-1)+1 = n+k by omega,he]
    · intro j hj hne
      have := mem_range.mp hj
      rw [add_assoc m,add_assoc n,ho (j+1) (by omega) (by omega) (by omega),sub_self]
  rw [backward f hu.step m R,backward f hu.step n R,sub_sub_sub_comm,← mul_sub,← mul_sub,h]
  have hb : (b:ℤ)^k * (b:ℤ)^(R-k) = (b:ℤ)^R := by rw [← pow_add,Nat.add_sub_of_le hk']
  linear_combination -(Q:ℤ)*z * hb

theorem impossible (hu : Integral b f Q u) (hb : 2 ≤ b) (hk : 0 < k) (hk' : k ≤ R)
    (he : contribution f (m+k) - contribution f (n+k) = z)
    (ho : ∀ j, 0 < j → j ≤ R → j ≠ k → contribution f (m+j) = contribution f (n+j))
    (hz : z ≠ 0) (hz' : (Q:ℤ) * |z| < (b:ℤ)^k)
    (h₁ : 2*(b:ℤ)^k*|u (m+R)| < (b:ℤ)^R)
    (h₂ : 2*(b:ℤ)^k*|u (n+R)| < (b:ℤ)^R) : False := by
  have h := difference hu hk hk' he ho
  have h3 : |(b:ℤ)^k * (u (m+R) - u (n+R))| < (b:ℤ)^R := by
    rw [abs_mul,abs_pow,Nat.abs_cast]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)) ?_
    linarith
  rw [h,abs_mul,abs_pow,Nat.abs_cast] at h3
  have heq : (b:ℤ)^k * (u m - u n) = Q*z := by
    have h4 := lt_of_mul_lt_mul_left (show (b:ℤ)^R * |(b:ℤ)^k * (u m-u n) - Q*z| <
      (b:ℤ)^R * 1 by simpa using h3) (by positivity)
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp h4)
  have hq := hu.pos
  have hne : u m - u n ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at heq
    exact mul_ne_zero (show (Q:ℤ) ≠ 0 by omega) hz heq.symm
  have ha := congrArg abs heq
  rw [abs_mul,abs_mul,abs_pow,Nat.abs_cast,Nat.abs_cast] at ha
  exact hz'.not_ge ((le_mul_of_one_le_right (by positivity) (Int.one_le_abs hne)).trans ha.le)

end Switch

end Patterns
