module
public import Mathlib

@[expose] public section

noncomputable section
namespace Subsum
open Finset

/-- Terms and tails use the one-based indexing of the paper. -/
def w (i : ℕ) : ℝ := 1 / (2 ^ i - 1)
def T (n : ℕ) : ℝ := ∑' j, w (n + 1 + j)
def E := T 0

def rem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => if w (i+1) ≤ rem x i then rem x i - w (i+1) else rem x i

def Pass (x : ℝ) (n : ℕ) : Prop :=
  0 ≤ x ∧ ∀ i ≤ n, rem x i ≤ T i

def depth (B x : ℝ) := ⌊x ^ B⌋₊

def steps (B : ℝ) (q : ℕ) := depth B (Real.logb 2 q)

def modulus (D : ℕ) (s : Bool) : ℕ := if s then 2^D+1 else 2^D-1

def shifted (D : ℕ) (s : Bool) (a : ℕ) (j : ℤ) : ℝ :=
  (a + 2*(j:ℝ))/(2*modulus D s)

def u (i : ℕ) : ℝ := 1 / 2^i

theorem up (i : ℕ) : 0 < u i := by unfold u; positivity

theorem anti : Antitone u :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem ustep (i : ℕ) : u i = 2 * u (i+1) := by
  unfold u
  rw [pow_succ]
  field_simp

theorem uadd (i j : ℕ) : u (i+j) = u i * u j := by simp [u,pow_add,mul_comm]

theorem usum (n : ℕ) : HasSum (fun j => u (n+1+j)) (u n) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (u (n+1))
  simp only [show ((1:ℝ) - 1/2)⁻¹ = 2 by norm_num, mul_comm _ (2:ℝ), ← ustep] at h
  refine h.congr_fun fun j => ?_
  rw [uadd]
  simp [u]

theorem approx {i : ℕ} (hi : 0 < i) :
    u i < w i ∧ w i - u i ≤ 2 * u (2*i) := by
  have hp : (2:ℝ) ≤ 2^i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ i from hi)
  have hd : 0 < (2:ℝ)^i - 1 := by linarith
  unfold u w
  rw [mul_comm 2 i,pow_mul]
  constructor
  · exact one_div_lt_one_div_of_lt hd (by linarith)
  · field_simp
    nlinarith

theorem tailSum (n : ℕ) : HasSum (fun j => w (n+1+j)) (T n) := by
  refine (Summable.of_nonneg_of_le (fun j => (up _).le.trans
    (approx (by omega : 0 < n+1+j)).1.le) ?_ ((usum n).summable.mul_left 3)).hasSum
  intro j
  change w _ ≤ 3 * u _
  linarith [(approx (by omega : 0 < n+1+j)).2,anti (by omega : n+1+j ≤ 2*(n+1+j))]

theorem tail_ge (n : ℕ) : u n ≤ T n :=
  hasSum_le (fun j => (approx (by omega : 0 < n+1+j)).1.le) (usum n) (tailSum n)

theorem tail_step (n : ℕ) : T n = w (n+1) + T (n+1) := by
  conv => lhs; unfold T
  rw [((tailSum n).summable.tsum_eq_zero_add)]
  simp [T,add_comm,add_left_comm]

theorem tail_lt (n : ℕ) : T (n+1) < w (n+1) := by
  let i := n+1
  have hp : 1 < (2:ℝ)^i := one_lt_pow₀ (by norm_num) (by unfold i; omega)
  have hu (j : ℕ) : w (i+1+j) < w i * u (0+1+j) := by
    have h : 1 < (2:ℝ)^(1+j) := one_lt_pow₀ (by norm_num) (by omega)
    unfold w u
    rw [add_assoc i,pow_add,zero_add]
    have hx : 0 < (2:ℝ)^i * 2^(1+j) - 1 := by nlinarith
    have hy : 0 < (2:ℝ)^i - 1 := by linarith
    field_simp
    linarith
  have hs := (usum 0).mul_left (w i)
  have ht := hasSum_lt (fun j => (hu j).le) (hu 0) (tailSum i) hs
  simpa only [u,pow_zero,div_one,mul_one] using ht

theorem E_lt_two : E < 2 := by
  unfold E
  rw [tail_step]
  have h := tail_lt 0
  norm_num [w] at h ⊢
  linarith

end Subsum
