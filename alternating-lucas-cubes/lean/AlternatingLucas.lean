module

public import LucasU.Final

@[expose] public section
namespace AlternatingLucas

/-- Lucas sequence of the first kind with trace P and norm Q. -/
def U (P Q : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => P * U P Q (n+1) - Q * U P Q n

theorem admissible {P Q : ℤ} (h : Q = -1 ∧ 1 ≤ P ∨ Q = 1 ∧ 3 ≤ P) :
    LucasU.Admissible P.toNat (-Q) := by
  unfold LucasU.Admissible
  omega

theorem U_eq {P Q : ℤ} (h : Q = -1 ∧ 1 ≤ P ∨ Q = 1 ∧ 3 ≤ P) :
    U P Q = LucasU.Useq P.toNat (-Q) := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    rw [U,LucasU.Useq,h0,h1,Int.toNat_of_nonneg (by omega : 0 ≤ P)]
    ring

theorem U_fib (k : ℕ) : U 1 (-1) k = (Nat.fib k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    rw [U,h0,h1,Nat.fib_add_two,Nat.cast_add]
    ring

/-- Theorem 1.1, indexed from n = 0 to give the first term a positive sign. -/
theorem alternating_cubes (P Q : ℤ) (h : Q = -1 ∧ 1 ≤ P ∨ Q = 1 ∧ 3 ≤ P) :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (U P Q (n+1) : ℝ)^3) := by
  rw [U_eq h]
  exact LucasU.irrational_alternating (admissible h)

/-- Corollary 1.2, all positive strides. -/
theorem alternating_strides (P Q : ℤ) (h : Q = -1 ∧ 1 ≤ P ∨ Q = 1 ∧ 3 ≤ P)
    (k : ℕ) (hk : 1 ≤ k) :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (U P Q (k*(n+1)) : ℝ)^3) := by
  rw [U_eq h]
  exact LucasU.irrational_stride (admissible h) hk

/-- The Fibonacci specialization in the title. -/
theorem fibonacci_cubes :
    Irrational (∑' n : ℕ, (-1:ℝ)^n / (Nat.fib (n+1) : ℝ)^3) := by
  simpa only [U_fib,Int.cast_natCast] using alternating_cubes 1 (-1) (by decide)

end AlternatingLucas
