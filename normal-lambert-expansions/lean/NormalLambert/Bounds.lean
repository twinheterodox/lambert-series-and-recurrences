module
public import LargeBases.Tails

@[expose] public section
/- The series expansion and tail estimates of LargeBases.Series and
   LargeBases.Tails, with no rationality or support conditions.
   Derived from Patterns.Witness (C. M. Hong, 26 December 2026,
   https://doi.org/10.5281/zenodo.25645461, CC BY 4.0). -/
namespace NormalLambert
open LargeBases E257 E257.Sieve Real Finset Filter
noncomputable section
open scoped Classical

structure Bound (f : ℕ → ℕ) (b M : ℕ) : Prop where
  base : 2 ≤ b
  bound : ∀ d, f d ≤ M

variable {f g : ℕ → ℕ} {b M y y' J n : ℕ} {C : ℝ}
variable (h : Bound f b M)
include h
theorem Bound.step (m : ℕ) : (b:ℝ) * tail f b m - tail f b (m+1) = F f (m+1) := by
  unfold tail
  rw [← tsum_mul_left, ← ((term_sum h.base h.bound m).mul_left _).tsum_sub
    (term_sum h.base h.bound (m+1))]
  simp_rw [term_step h.base]
  rw [tsum_eq_sum (s:=(m+1).divisors) (fun d hd => ite_eq_right hd)]
  simp only [F,Nat.cast_sum]
  exact sum_congr rfl fun d hd => ite_eq_left hd

theorem Bound.lambert_series : HasSum (fun n => (F f n:ℝ) * (1/(b:ℝ))^n) (value f b) := by
  have hs : Summable (Function.uncurry (entry f b)) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry,entry]; split <;> positivity)).mpr
    refine ⟨fun d => (row h.base d).summable, ?_⟩
    simp only [Function.uncurry,fun d => (row (f:=f) h.base d).tsum_eq]
    exact term_sum h.base h.bound 0
  have col (n : ℕ) : (∑' d, entry f b d n) = (F f n:ℝ) * (1/(b:ℝ))^n := by
    rw [tsum_eq_sum (f:=fun d => entry f b d n) (s:=n.divisors) (fun d hd => ite_eq_right hd)]
    simp only [F,Nat.cast_sum,sum_mul]
    exact sum_congr rfl (fun d hd => ite_eq_left hd)
  have hc := hs.prod_symm.prod.hasSum
  simp only [Function.uncurry, Prod.swap_prod_mk, col] at hc
  convert hc using 1
  rw [← initial]
  unfold tail
  simpa only [fun d => (row (f:=f) h.base d).tsum_eq, col] using hs.tsum_comm.symm

theorem Bound.tail_series (m : ℕ) :
    HasSum (fun j : ℕ => (F f (m+j+1):ℝ) * (1/(b:ℝ))^(j+1)) (tail f b m) := by
  have hb := h.base
  induction m with
  | zero =>
    have hs := (hasSum_nat_add_iff' 1).mpr h.lambert_series
    simpa [initial,F] using hs
  | succ m ih =>
    have hs := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (b:ℝ)
    have h0 : (b:ℝ) ≠ 0 := by positivity
    simp only [sum_range_one,add_zero,Nat.zero_add,pow_one] at hs
    have eq : tail f b (m+1) = (b:ℝ) * (tail f b m - (F f (m+1):ℝ)*(1/b)) := by
      rw [mul_sub]
      have t := h.step m
      rw [sub_eq_iff_eq_add.mp t]
      field_simp
      ring
    rw [eq]
    refine hs.congr_fun ?_
    intro j
    rw [show m+1+j = m+(j+1) by omega,pow_succ _ (j+1)]
    field_simp
theorem Bound.estimate (hj : 0 < J) (hc : 0 ≤ C)
    (hs : ∀ j, 0 < j → j ≤ n → j ≠ J → diff f y y' j ≤ 0)
    (hl : ∀ j, n < j → j ≠ J → diff f y y' j ≤ C*exp ((j:ℝ)/4)) :
    tail f b y - tail f b y' - diff f y y' J / (b:ℝ)^J ≤ err b C n := by
  obtain ⟨E,he,hE⟩ := LargeBases.remainder h.base hc n
  have hsum := ((h.tail_series y).sub (h.tail_series y')).sub
    (hasSum_ite_eq (J-1) (diff f y y' J / (b:ℝ)^J))
  refine (hasSum_le ?_ hsum hE).trans he
  intro i
  rw [← sub_mul]
  change diff f y y' (i+1) * _ - _ ≤ _
  by_cases h1 : i+1 = J
  · rw [ite_eq_left (show i = J-1 by omega),h1,one_div,inv_pow,← div_eq_mul_inv,sub_self]
    have hn := ratio_nn b
    split <;> positivity
  rw [ite_eq_right (show i ≠ J-1 by omega),sub_zero]
  split
  next hi =>
    refine (mul_le_mul_of_nonneg_right (hl (i+1) (by omega) h1)
      (by positivity : 0 ≤ (1/(b:ℝ))^(i+1))).trans_eq ?_
    rw [show ((↑(i+1:ℕ):ℝ)/4) = (↑(i+1:ℕ):ℝ)*(1/4) by ring,
      exp_nat_mul,ratio,div_pow,div_pow,one_pow]
    ring
  next hi => exact mul_nonpos_of_nonpos_of_nonneg (hs (i+1) (by omega) (by omega) h1) (by positivity)

variable {s : Bool → ℕ} {W H j x B : ℕ}

theorem Bound.late (hg : Good s W H x) (he : H < j) (i : Bool)
    (z : ℕ) : diff f (cutAt s W x i) z j ≤ budget * M * exp ((j:ℝ)/4) := by
  have ht := hg.2 i j (by omega)
  rw [LargeBases.cost,ite_eq_right (not_le.mpr he)] at ht
  unfold diff
  refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
  refine (Nat.cast_le.mpr (F_le h.bound _)).trans ?_
  rw [Nat.cast_mul,mul_right_comm budget]
  exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)


theorem Bound.integral (hg : Bound g b M) (he : value f b = value g b) (m : ℕ) :
    ∃ z : ℤ, (z:ℝ) = tail f b m - tail g b m := by
  induction m with
  | zero => exact ⟨0,by rw [initial,initial,he,sub_self,Int.cast_zero]⟩
  | succ m ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(b:ℤ)*z - F f (m+1) + F g (m+1), ?_⟩
    push_cast
    rw [hz]
    linarith [h.step m,hg.step m]

end
end NormalLambert
