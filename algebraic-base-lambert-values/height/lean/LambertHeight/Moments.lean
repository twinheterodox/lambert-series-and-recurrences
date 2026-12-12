module

public import LambertHeight.Discrepancy

@[expose] public section
noncomputable section
namespace LambertHeight.Sieve
open Finset
variable {P : Primes} {C : ℝ}

def M1 (P : Primes) (m : ℕ) := ∑ d ∈ range m, w P d*d
def M2 (P : Primes) (m : ℕ) := ∑ d ∈ range m, w P d*(d:ℝ)^2
def E1 (P : Primes) (m : ℕ) :=
  (m:ℝ)*err P m - M1 P m + density P*m*((m:ℝ)-1)/2
def E2 (P : Primes) (m : ℕ) :=
  (m:ℝ)^2*err P m - M2 P m + density P*m*((m:ℝ)-1)*(2*m-1)/6

theorem E1_bound (he : ∀ m, |err P m| ≤ C) (m : ℕ) : |E1 P m| ≤ m*C := by
  induction m with
  | zero => simp [E1,M1]
  | succ m ih =>
    have hi : E1 P (m+1) = E1 P m + err P (m+1) := by
      simp only [E1,M1,err,sum_range_succ,Nat.cast_succ]
      ring
    rw [hi,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le ..).trans (add_le_add ih (he _))

theorem E2_bound (he : ∀ m, |err P m| ≤ C) (m : ℕ) : |E2 P m| ≤ (m:ℝ)^2*C := by
  induction m with
  | zero => simp [E2,M2]
  | succ m ih =>
    have hi : E2 P (m+1) = E2 P m + (2*m+1)*err P (m+1) := by
      simp only [E2,M2,err,sum_range_succ,Nat.cast_succ]
      ring
    rw [hi,Nat.cast_succ]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*m+1)]
    exact (add_le_add ih (mul_le_mul_of_nonneg_left (he _) (by positivity))).trans_eq (by ring)

theorem first (hd : |density P| ≤ C) (he : ∀ m, |err P m| ≤ C) (m : ℕ) :
    |M1 P m - density P*(m:ℝ)^2/2| ≤ 3*m*C := by
  have ha := abs_le.mp (E1_bound he m)
  have hb := abs_le.mp (he m)
  have hc := abs_le.mp hd
  have hm := Nat.cast_nonneg (α := ℝ) m
  unfold E1 at ha
  rw [abs_le]
  constructor <;> linarith only [ha,mul_le_mul_of_nonneg_left hb.1 hm,
    mul_le_mul_of_nonneg_left hb.2 hm,mul_le_mul_of_nonneg_left hc.1 hm,
    mul_le_mul_of_nonneg_left hc.2 hm]

theorem second (hd : |density P| ≤ C) (he : ∀ m, |err P m| ≤ C) (m : ℕ) :
    |M2 P m - density P*(m:ℝ)^3/3| ≤ 3*(m:ℝ)^2*C := by
  have ha := abs_le.mp (E2_bound he m)
  have hb := abs_le.mp (he m)
  have hc := abs_le.mp hd
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hn := sq_nonneg (m:ℝ)
  have ht : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
  unfold E2 at ha
  rw [abs_le]
  constructor <;> linarith only [ha,mul_le_mul_of_nonneg_left hb.1 hn,
    mul_le_mul_of_nonneg_left hb.2 hn,mul_le_mul_of_nonneg_left hc.1 hn,
    mul_le_mul_of_nonneg_left hc.2 hn,mul_le_mul_of_nonneg_left hc.1 hm,
    mul_le_mul_of_nonneg_left hc.2 hm,mul_le_mul_of_nonneg_right ht ((abs_nonneg _).trans hd)]

end LambertHeight.Sieve
