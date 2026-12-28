module
public import Carries.Truncate

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

variable {X N : ℕ} {f g : ℕ → ℝ}

theorem fract_le {x : ℝ} (h : 0 ≤ x) : Int.fract x ≤ x := by
  rw [Int.fract]
  exact sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr h)

theorem fract_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    Int.fract (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Int.fract (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (Int.fract_add_le _ _).trans (add_le_add le_rfl ih)

theorem dyadic (n X : ℕ) :
    ∑ m ∈ range X, Int.fract (2^m*q n) ≤ 1 - q n := by
  induction n generalizing X with
  | zero =>
    have hz (m : ℕ) : Int.fract ((2:ℝ)^m) = 0 := by
      simpa using (Int.fract_natCast (R := ℝ) ((2:ℕ)^m))
    simp [q,hz]
  | succ n ih =>
    have h : q (n+1)*2 = q n := by rw [q,pow_succ,q]; ring
    cases X with
    | zero => simp only [sum_range_zero]; exact sub_nonneg.mpr (by
        simpa [show q 0 = 1 by simp [q]] using q_le (Nat.zero_le (n+1)))
    | succ X =>
      have he (m : ℕ) : 2^(m+1)*q (n+1) = 2^m*q n := by
        rw [pow_succ,mul_assoc,mul_comm (2:ℝ),h]
      rw [sum_range_succ']
      simp only [he,pow_zero,one_mul]
      linarith [ih X,fract_le (q_pos (n+1)).le]

theorem power_cost (n k X : ℕ) :
    ∑ m ∈ range X, Int.fract (2^m*(q n*2^k)) ≤ 1 := by
  have h := dyadic n (k+X)
  rw [sum_range_add] at h
  have he (m : ℕ) : 2^(k+m)*q n = 2^m*(q n*2^k) := by rw [pow_add]; ring
  simp only [he] at h
  linarith [q_pos n,sum_nonneg (s := range k) (fun m _ => Int.fract_nonneg (2^m*q n))]

def charge (r : ℝ) (m : ℕ) := Int.fract (2^m*r)

theorem trunc_cost (X N : ℕ)
    (h : ∀ i, (∑ m ∈ range X, Int.fract (2^m*(q (i+1)*f i))) ≤ g i) :
    ∑ m ∈ range X, charge (truncVal f N) m ≤ ∑ i ∈ range N, g i := by
  unfold charge truncVal
  simp only [mul_sum]
  apply (sum_le_sum (s := range X) (fun m _ =>
    fract_sum (range N) (fun i => 2^m*(q (i+1)*f i)))).trans
  rw [sum_comm]
  exact sum_le_sum fun i _ => h i

theorem dyadic_mean {P : ℕ} (hp : 0 < P) (X : ℕ)
    (h : ∀ i, f i = 0 ∨ P ∣ i+1 ∧ ∃ k : ℕ, f i = 2^k) :
    mean X (charge (truncVal f (3*X))) ≤ 3/P := by
  have h0 (i : ℕ) :
      ∑ m ∈ range X, Int.fract (2^m*(q (i+1)*f i)) ≤ test P i := by
    rcases h i with he | ⟨hd,k,hk⟩
    · simp [he,test]; split <;> norm_num
    rw [hk,test,ite_eq_left hd]
    exact power_cost _ _ _
  by_cases hx : X = 0
  · simp [mean,hx]; positivity
  apply (div_le_div_of_nonneg_right (trunc_cost X (3*X) h0)
    (by positivity : 0 ≤ (X:ℝ))).trans
  have he := test_le hp (3*X)
  rw [mean,div_le_div_iff₀ (by positivity) (by positivity)] at he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using he

end Carries
