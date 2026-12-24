module

public import RareRepeats.SparseLambert.Kernel

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem step (b e n : ℕ) (hb : 2 ≤ b) :
    (b:ℝ) * kernel b e n - kernel b e (n+1) =
      (if e ∣ n+1 then 1 else 0 : ℝ) := by
  by_cases he : e = 0
  · simp [he,kernel_zero]
  have h := Nat.mod_lt n (show 0 < e by omega)
  have heq : (n+1)%e = (n%e+1)%e := (Nat.mod_add_mod _ _ _).symm
  rw [kernel, kernel, ← mul_div_assoc, ← pow_succ', heq]
  rcases lt_or_eq_of_le (show n%e+1 ≤ e by omega) with hl|hl
  · have hd : ¬e ∣ n+1 := by
      intro h'; rw [Nat.mod_eq_zero_of_dvd h', Nat.mod_eq_of_lt hl] at heq; omega
    rw [Nat.mod_eq_of_lt hl, sub_self, ite_eq_right hd]
  · have hd : e ∣ n+1 := Nat.dvd_of_mod_eq_zero (by rw [heq,hl,Nat.mod_self])
    have h' : (b:ℝ)^e - 1 ≠ 0 := by linarith [power b e hb (by omega)]
    rw [hl, Nat.mod_self, pow_zero, ← sub_div, div_self h', ite_eq_left hd]

theorem translate (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) (n : ℕ) :
    (b:ℝ) * series b a n - series b a (n+1) = (increment a n : ℝ) := by
  have e : ∀ i, (b:ℝ) * term b a n i - term b a (n+1) i =
      ((if i ∣ n+1 then a i else 0 : ℤ) : ℝ) := by
    intro i
    rw [term, term, mul_left_comm, ← mul_sub, step b i n hb]; split <;> simp
  rw [series, series, ← tsum_mul_left, ← ((convergence b a hb ha n).mul_left _).tsum_sub
    (convergence b a hb ha (n+1)), funext e, increment, Int.cast_sum]
  apply tsum_eq_sum
  intro i hi; simp only [mem_range] at hi
  rw [ite_eq_right (show ¬i ∣ n+1 from fun h => hi (Nat.lt_succ_of_le
    (Nat.le_of_dvd (by omega) h))), Int.cast_zero]

theorem grid_nat (b Q : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a))
    (hg : Grid Q (series b a 0)) (n : ℕ) : Grid Q (series b a n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    use b*z - Q*increment a n
    rw [show series b a (n+1) = (b:ℝ)*series b a n - increment a n by linarith [translate b a hb ha n]]
    push_cast
    rw [mul_sub, mul_left_comm, hz]

theorem grid_sum (Q : ℕ) {ι : Type} (s : Finset ι) (σ : ι → ℤ) (x : ι → ℝ)
    (h : ∀ i, Grid Q (x i)) :
    Grid Q (∑ i ∈ s, (σ i : ℝ) * x i) := by
  choose z hz using h
  use ∑ i ∈ s, σ i * z i
  rw [mul_sum, Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm, hz i, Int.cast_mul]

theorem grid_lower (Q : ℕ) (hQ : 0 < Q) (x : ℝ) (hx : Grid Q x) (hne : x ≠ 0) :
    1 ≤ (Q:ℝ) * |x| := by
  obtain ⟨z,hz⟩ := hx
  have h : z ≠ 0 := by
    intro he; rw [he,Int.cast_zero] at hz
    exact mul_ne_zero (by positivity) hne hz
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q), ← abs_mul, hz]
  exact_mod_cast Int.one_le_abs h

end SparseLambert
