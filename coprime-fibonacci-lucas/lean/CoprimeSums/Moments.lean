module

public import CoprimeSums.Scale

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve

def hits (E : Finset ℕ) (a : ℕ) := #(E.filter fun n => n ∣ a)

def wt (j : ℕ) : ℝ := 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2)

theorem wt_factor (j : ℕ) : wt j = 1 / (((j:ℝ)+1)*(j+2)) := by
  unfold wt
  field_simp
  ring

theorem wt_nn (j : ℕ) : 0 ≤ wt j := by rw [wt_factor]; positivity

theorem wt_sum (L : ℕ) : ∑ j ∈ range L, wt j ≤ 1 := by
  have h (j : ℕ) : wt j = 1 / ((j:ℝ)+1) - 1 / (((j+1:ℕ):ℝ)+1) := by
    unfold wt
    push_cast
    ring
  simp_rw [h]
  rw [sum_range_sub']
  simp only [Nat.cast_zero, zero_add, div_one]
  exact sub_le_self _ (by positivity)

variable {X E : Finset ℕ} {Q : ℕ} {C : ℝ}

def weightedSum (Q : ℕ) (E : Finset ℕ) (L t : ℕ) (a : ℕ → ℕ) :=
  ∑ j ∈ range L, wt j * (hits E (a j + Q*t) : ℝ)

theorem weighted_nn (Q : ℕ) (E : Finset ℕ) (L t : ℕ) (a : ℕ → ℕ) :
    0 ≤ weightedSum Q E L t a :=
  sum_nonneg fun j _ => mul_nonneg (wt_nn j) (by positivity)

theorem weighted_mean (h : ∀ a : ℕ, ∑ t ∈ X, (hits E (a + Q*t) : ℝ) ≤ C)
    (hc : 0 ≤ C) (L : ℕ) (a : ℕ → ℕ) : ∑ t ∈ X, weightedSum Q E L t a ≤ C := by
  unfold weightedSum
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range L, wt j * C := sum_le_sum fun j _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h _) (wt_nn j)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hc (wt_sum L)

theorem weighted_each {a : ℕ → ℕ} {L j t : ℕ} {U : ℕ} (hj : j < L)
    (h : weightedSum Q E L t a ≤ U) :
    hits E (a j + Q*t) ≤ U * (j+1)*(j+2) := by
  have hh : wt j * (hits E (a j + Q*t) : ℝ) ≤ U :=
    (single_le_sum (f := fun i => wt i * (hits E (a i + Q*t) : ℝ))
      (fun i _ => mul_nonneg (wt_nn i) (by positivity)) (mem_range.mpr hj)).trans h
  rw [wt_factor, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), ← mul_assoc] at hh
  exact_mod_cast hh

theorem choose_two (hx : X.Nonempty) {H m : ℕ} (hh : 0 < H)
    (I W : ℕ → ℝ) (hi : ∀ t, 0 ≤ I t) (hw : ∀ t, 0 ≤ W t)
    (ha : ∑ t ∈ X, I t ≤ #X * (256 * (H:ℝ) * (m+1)))
    (hb : ∑ t ∈ X, W t ≤ #X * (2048 * (H:ℝ)^2)) :
    ∃ t ∈ X, I t ≤ 2304 * (H:ℝ) * (m+1) ∧ W t ≤ 2304 * (H:ℝ)^2 := by
  by_contra! hn
  have hp : (0 : ℝ) < H := by positivity
  have ht : ∑ _t ∈ X, 2304 * (H:ℝ)^2 * (m+1) <
      ∑ t ∈ X, ((H:ℝ) * I t + ((m:ℝ)+1) * W t) := by
    refine sum_lt_sum_of_nonempty hx ?_
    intro t h
    by_cases h1 : I t ≤ 2304 * (H:ℝ) * (m+1)
    · have h2 := mul_lt_mul_of_pos_left (hn t h h1) (by positivity : (0:ℝ) < m+1)
      linarith [mul_nonneg hp.le (hi t)]
    · have h2 := mul_lt_mul_of_pos_left (lt_of_not_ge h1) hp
      linarith [mul_nonneg (by positivity : (0:ℝ) ≤ m+1) (hw t)]
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  linarith [mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ m+1)]

theorem simultaneous {H m L : ℕ} {F : Finset ℕ} (hx : X.Nonempty) (hh : 0 < H)
    (he : ∀ a : ℕ, ∑ t ∈ X, (hits E (a + Q*t) : ℝ) ≤ #X * (512 * (H:ℝ)))
    (hf : ∀ a : ℕ, ∑ t ∈ X, (hits F (a + Q*t) : ℝ) ≤ #X * (256 * ((m:ℝ)+1)))
    (b : ℕ) {ι : Type} (T : Finset ι) (ht : #T ≤ 4*H) (a : ι → ℕ → ℕ) :
    ∃ t ∈ X, (∑ j ∈ Icc 1 H, hits F (b+Q*t+j)) ≤ 2304*H*(m+1) ∧
      ∀ i ∈ T, ∀ j < L, hits E (a i j + Q*t) ≤ 2304*H^2*(j+1)*(j+2) := by
  let I := fun t => ∑ j ∈ Icc 1 H, (hits F (b+Q*t+j) : ℝ)
  let W := fun t => ∑ i ∈ T, weightedSum Q E L t (a i)
  have hi : ∑ t ∈ X, I t ≤ #X * (256 * (H:ℝ) * (m+1)) := by
    unfold I
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => (#X:ℝ) * (256 * (m+1))) ?_).trans ?_
    · intro j _
      simp_rw [add_right_comm b (Q*_) j]
      exact hf _
    · simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  have hw : ∑ t ∈ X, W t ≤ #X * (2048 * (H:ℝ)^2) := by
    unfold W
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => weighted_mean he (by positivity) L (a i))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hc : (#T:ℝ) ≤ 4 * H := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ #X * (512 * (H:ℝ)))]
  obtain ⟨t,h,hi',hw'⟩ := choose_two hx hh I W (by intro t; unfold I; positivity)
    (fun _ => sum_nonneg fun _ _ => weighted_nn _ _ _ _ _) hi hw
  refine ⟨t,h,?_,?_⟩
  · unfold I at hi'
    exact_mod_cast hi'
  intro i hI j hj
  apply weighted_each hj
  have hW : weightedSum Q E L t (a i) ≤ 2304 * (H:ℝ)^2 :=
    (single_le_sum (f := fun i => weightedSum Q E L t (a i))
      (fun _ _ => weighted_nn _ _ _ _ _) hI).trans hw'
  push_cast
  exact hW

end Sieve
end CoprimeSums
