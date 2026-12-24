module

public import RareRepeats.SparseLambert.Average

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem initial (b e W : ℕ) (hb : 2 ≤ b) (he : 0 < e) (hw : 0 < W) :
    (e:ℝ) * ∑ j ∈ range W, kernel b e j ≤ 2 * W := by
  rcases le_total e W with h|h
  · let t := W/e+1
    have hh := periods b e 1 0 t hb he
    simp only [Nat.gcd_one_right,Nat.div_one,one_mul,zero_add] at hh
    have hk : kernel b 1 0 ≤ 1 := by
      simp only [kernel,Nat.zero_mod,pow_zero,pow_one]
      have : (2:ℝ) ≤ b := by exact_mod_cast hb
      apply (div_le_iff₀ (by linarith : (0:ℝ)<b-1)).mpr
      linarith
    have hl : W ≤ t*e := by rw [mul_comm];exact (Nat.lt_mul_div_succ W he).le
    calc
      _ ≤ (e:ℝ) * ∑ j ∈ range (t*e), kernel b e j :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hl)
          (fun i _ _ => nonnegative b e i hb)) (by positivity)
      _ ≤ (e:ℝ) * t := by
        exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_of_le_one_right (by positivity) hk))
          (by positivity)
      _ ≤ _ := by
        exact_mod_cast (show e*t ≤ 2*W by unfold t;rw [mul_add,mul_one];have := Nat.mul_div_le W e;omega)
  have hh := power b e hb he
  have h₁ : ∑ j ∈ range W, (b:ℝ)^j ≤ (b:ℝ)^W := by
    have ht : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hsum : 0 ≤ ∑ j ∈ range W, (b:ℝ)^j := by positivity
    nlinarith [geom_sum_mul (b:ℝ) W]
  have h₂ : (e:ℝ) ≤ W*(b:ℝ)^(e-W) := by
    have hx : e-W+1 ≤ b^(e-W) := (Nat.lt_two_pow_self (n := e-W)).trans_le
      (Nat.pow_le_pow_left hb _)
    exact_mod_cast (show e ≤ W*b^(e-W) by
      apply le_trans _ (Nat.mul_le_mul_left W hx)
      nlinarith [Nat.sub_add_cancel h])
  have hl : ∑ j ∈ range W, kernel b e j =
      (∑ j ∈ range W, (b:ℝ)^j) / ((b:ℝ)^e-1) := by
    rw [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [kernel,Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le h),div_eq_mul_inv]
  rw [hl,← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : (0:ℝ) < (b:ℝ)^e-1)).mpr
  calc
    _ ≤ (W*(b:ℝ)^(e-W)) * (b:ℝ)^W := by gcongr
    _ = W*(b:ℝ)^e := by rw [mul_assoc,← pow_add,Nat.sub_add_cancel h]
    _ ≤ _ := by nlinarith [show (0:ℝ) ≤ W by positivity]

theorem crude (b e M x X : ℕ) (hb : 2 ≤ b) (he : 0 < e)
    (hx : x < M) (hX : 0 < X) :
    (e:ℝ) * ∑ j ∈ range X, kernel b e (x+M*j) ≤ X * (2*(M:ℝ)) := by
  have hm : 0 < M := by omega
  calc
    _ ≤ (e:ℝ) * ∑ j ∈ range (M*X), kernel b e j := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum_of_injOn (fun j => x+M*j) ?_ ?_ (fun _ _ => le_rfl)
        (fun i _ _ => nonnegative b e i hb)
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hw := Nat.mul_le_mul_left M (mem_range.mp hj)
      rw [Nat.mul_succ] at hw
      exact mem_range.mpr (by omega)
    _ ≤ 2 * ((M*X:ℕ):ℝ) := initial b e _ hb he (by positivity)
    _ = _ := by push_cast;ring

theorem fine (b e M x X : ℕ) (hb : 2 ≤ b) (he : 0 < e) (heX : e ∣ X) (L : ℝ)
    (h : (e.gcd M : ℝ) * kernel b (e.gcd M) x ≤ L) :
    (e:ℝ) * ∑ j ∈ range X, kernel b e (x+M*j) ≤ X * L := by
  let g := e.gcd M
  let q := e/g
  have hq : q*g = e := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  obtain ⟨t,ht⟩ := (show q ∣ X from dvd_trans ⟨g,hq.symm⟩ heX)
  rw [mul_comm] at ht
  rw [ht]
  calc
    _ ≤ (e:ℝ) * (t*kernel b g x) := mul_le_mul_of_nonneg_left (periods b e M x t hb he)
      (by positivity)
    _ = ((t*q:ℕ):ℝ) * (g*kernel b g x) := by
      have h₁ : (q:ℝ)*g = e := by exact_mod_cast hq
      push_cast;rw [← h₁];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end SparseLambert
