module
public import Patterns.Dyadic

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box Real
open scoped Classical

def bit (a : ℕ) (x : ℤ) : ℝ := if x ≤ (a:ℤ) then 1 else 0

lemma bit_sum (a T : ℕ) (ht : 0 < T) :
    ∑ x ∈ Icc (1:ℤ) T, bit a x = (T:ℝ)*freq a T := by
  unfold bit freq
  rw [← sum_filter,show (Icc (1:ℤ) T).filter (· ≤ (a:ℤ)) = Icc (1:ℤ) (min a T:ℕ) by
    ext x; simp; omega,sum_const,Int.card_Icc,nsmul_eq_mul,mul_one,
    show ((↑(min a T):ℤ)+1-1).toNat = min a T by omega,mul_div_cancel₀ _ (by positivity)]

lemma bit_bound (a T : ℕ) (ht : 0 < T) (u : ℝ) (hu : |u| ≤ 1) :
    ∑ x ∈ Icc (1:ℤ) T, exp (u * (bit a x - freq a T)) ≤
    T * exp (u^2 * (freq a T * (1-freq a T))) := by
  let p := freq a T
  let q := fun x => bit a x
  obtain ⟨hp,hp'⟩ := between a T ht
  have hq : ∑ x ∈ Icc (1:ℤ) T, q x = T*p := bit_sum a T ht
  calc
    _ ≤ ∑ x ∈ Icc (1:ℤ) T, ((1-u*p+u^2*p^2) + (u+u^2*(1-2*p))*q x) := by
      apply sum_le_sum
      intro x _
      have hx : 0 ≤ q x ∧ q x ≤ 1 ∧ (q x)^2 = q x := by unfold q bit; split <;> norm_num
      have hi : |u*(q x-p)| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul hu (show |q x-p| ≤ 1 from abs_le.mpr (by unfold p; constructor <;> linarith)) (abs_nonneg _) zero_le_one
      have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hi)).2
      change exp (u*(q x-p)) ≤ _
      linarith [congrArg (fun t : ℝ => u^2*t) hx.2.2]
    _ = T * (u^2 * (p * (1-p)) + 1) := by
      rw [sum_add_distrib,← mul_sum,hq,sum_const,nsmul_eq_mul,Int.card_Icc,
        show ((T:ℤ)+1-1).toNat = T by omega]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

variable {σ : Type*} [Fintype σ]

def samples (h : σ → ℕ) := Fintype.piFinset fun i => Icc (1:ℤ) (h i)
def mean (h a : σ → ℕ) := ∑ i, freq (a i) (h i)
def tally (a : σ → ℕ) (x : σ → ℤ) := ∑ i, bit (a i) (x i)
def diff (h a : σ → ℕ) (x : σ → ℤ) := tally a x - mean h a

theorem moment (h a : σ → ℕ) (hh : ∀ i, 0 < h i) {u : ℝ} (hu : |u| ≤ 1) :
    ∑ x ∈ samples h, exp (u*diff h a x) ≤
    (samples h).card * exp (u^2 * ∑ i, freq (a i) (h i)*(1-freq (a i) (h i))) := by
  have he (x : σ → ℤ) : exp (u * diff h a x) =
      ∏ i, exp (u * (bit (a i) (x i) - freq (a i) (h i))) := by
    rw [diff,tally,mean,← sum_sub_distrib,mul_sum,Real.exp_sum]
  simp_rw [he]
  let F (i : σ) (x : ℤ) := exp (u*(bit (a i) x - freq (a i) (h i)))
  unfold samples
  rw [← prod_univ_sum (fun i => Icc (1:ℤ) (h i)) F,Fintype.card_piFinset,
    Nat.cast_prod,mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
  intro i _
  rw [Int.card_Icc,show ((h i:ℤ)+1-1).toNat = h i by omega]
  exact bit_bound (a i) _ (hh i) u hu

theorem prob (h a : σ → ℕ) (hh : ∀ i, 0 < h i) {u c : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hv : ∑ i, freq (a i) (h i)*(1-freq (a i) (h i)) ≤ 2*c) :
    (((samples h).filter fun x => 4*u*c < |diff h a x|).card:ℝ) ≤
      (samples h).card * (2 * exp (-(2*u^2*c))) := by
  let E := (samples h).filter fun x => 4*u*c < |diff h a x|
  have hm (v : ℝ) (he : |v| = u) : ∑ x ∈ samples h, exp (v*diff h a x) ≤
      (samples h).card * exp (2*u^2*c) := by
    refine (moment h a hh (he.trans_le hu')).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    rw [← sq_abs v,he]
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg u)]
  have hb : (E.card:ℝ)*exp (4*u^2*c) ≤
      ∑ x ∈ samples h, (exp (u*diff h a x) + exp (-u*diff h a x)) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun _ _ _ => by positivity)
    intro x hx
    have h1 := mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le hu.le
    rcases le_total 0 (diff h a x) with h2 | h2
    · rw [abs_of_nonneg h2] at h1
      exact (exp_le_exp.mpr (by linarith : 4*u^2*c ≤ u * diff h a x)).trans (by linarith [exp_pos (-u * diff h a x)])
    · rw [abs_of_nonpos h2] at h1
      exact (exp_le_exp.mpr (by linarith : 4*u^2*c ≤ -u * diff h a x)).trans (by linarith [exp_pos (u * diff h a x)])
  rw [sum_add_distrib] at hb
  apply le_of_mul_le_mul_right _ (exp_pos (4*u^2*c))
  rw [mul_assoc _ _ (exp _),mul_assoc 2 _ (exp _),← exp_add,show -(2*u^2*c)+4*u^2*c = 2*u^2*c by ring]
  change (E.card:ℝ) * _ ≤ _
  linarith [hm u (abs_of_pos hu),hm (-u) (by rw [abs_neg,abs_of_pos hu])]

end Prism

end Patterns
