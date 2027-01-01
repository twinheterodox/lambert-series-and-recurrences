module
public import LargeBases.Series

@[expose] public section
/- The three series identities of LargeBases.Series, generalized to bounded
   sequences of arbitrary support, including finite prefixes. -/
namespace Multiplicity
open Finset LargeBases
noncomputable section
variable {b M : ℕ} {f : ℕ → ℕ}

theorem step (hb : 2 ≤ b) (hf : ∀ i, f i ≤ M) (m : ℕ) : (b:ℝ) * tail f b m - tail f b (m+1) = F f (m+1) := by
  unfold tail
  rw [← tsum_mul_left, ← ((term_sum hb hf m).mul_left _).tsum_sub
    (term_sum hb hf (m+1))]
  simp_rw [term_step hb]
  rw [tsum_eq_sum (s:=(m+1).divisors) (fun d hd => ite_eq_right hd)]
  simp only [F,Nat.cast_sum]
  exact sum_congr rfl fun d hd => ite_eq_left hd

theorem lambert_series (hb : 2 ≤ b) (hf : ∀ i, f i ≤ M) : HasSum (fun n => (F f n:ℝ) * (1/(b:ℝ))^n) (value f b) := by
  have hs : Summable (Function.uncurry (entry f b)) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry,entry]; split <;> positivity)).mpr
    refine ⟨fun d => (row hb d).summable, ?_⟩
    simp only [Function.uncurry,fun d => (row (f:=f) hb d).tsum_eq]
    exact term_sum hb hf 0
  have col (n : ℕ) : (∑' d, entry f b d n) = (F f n:ℝ) * (1/(b:ℝ))^n := by
    rw [tsum_eq_sum (f:=fun d => entry f b d n) (s:=n.divisors) (fun d hd => ite_eq_right hd)]
    simp only [F,Nat.cast_sum,sum_mul]
    exact sum_congr rfl (fun d hd => ite_eq_left hd)
  have hc := hs.prod_symm.prod.hasSum
  simp only [Function.uncurry, Prod.swap_prod_mk, col] at hc
  convert hc using 1
  rw [← initial]
  unfold tail
  simpa only [fun d => (row (f:=f) hb d).tsum_eq, col] using hs.tsum_comm.symm

theorem tail_series (hb : 2 ≤ b) (hf : ∀ i, f i ≤ M) (m : ℕ) :
    HasSum (fun j : ℕ => (F f (m+j+1):ℝ) * (1/(b:ℝ))^(j+1)) (tail f b m) := by
  induction m with
  | zero =>
    have hs := (hasSum_nat_add_iff' 1).mpr (lambert_series hb hf)
    simpa [initial,F] using hs
  | succ m ih =>
    have hs := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (b:ℝ)
    have h0 : (b:ℝ) ≠ 0 := by positivity
    simp only [sum_range_one,add_zero,Nat.zero_add,pow_one] at hs
    have eq : tail f b (m+1) = (b:ℝ) * (tail f b m - (F f (m+1):ℝ)*(1/b)) := by
      rw [mul_sub]
      have t := step hb hf m
      rw [sub_eq_iff_eq_add.mp t]
      field_simp
      ring
    rw [eq]
    refine hs.congr_fun ?_
    intro j
    rw [show m+1+j = m+(j+1) by omega,pow_succ _ (j+1)]
    field_simp

theorem integral (hb : 2 ≤ b) (hf : ∀ i, f i ≤ M) (n : ℕ) :
    ∃ z : ℤ, (z:ℝ) = (b:ℝ)^n * value f b - tail f b n := by
  induction n with
  | zero => exact ⟨0,by simp [initial]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨b*z + F f (n+1),?_⟩
    push_cast
    rw [hz,pow_succ]
    linear_combination -(step hb hf n)

end
end Multiplicity
