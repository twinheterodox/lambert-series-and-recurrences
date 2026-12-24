module

public import RareRepeats.LambertVariation.Uniform

@[expose] public section
noncomputable section
namespace LambertVariation.Sequence
open Finset Real Filter
open scoped Topology Classical

variable {f : ℕ → ℤ} {b : ℕ} (A : Sequence b f)
include A

theorem count_nn (n : ℕ) : 0 ≤ contribution f n :=
  sum_nonneg fun d _ => A.nonneg d

theorem count_le (n : ℕ) :
    (contribution f n:ℝ) ≤ (A.C:ℝ)*n.divisors.card := by
  unfold contribution
  rw [Int.cast_sum]
  refine le_trans (sum_le_sum (g:=fun _ => (A.C:ℝ)) (fun d _ => ?_)) ?_
  · exact_mod_cast (le_abs_self _).trans (A.bound d)
  · rw [sum_const,nsmul_eq_mul,mul_comm]

theorem read_nn (m : ℕ) : 0 ≤ reading b f m :=
  (A.sum m).nonneg (fun i => div_nonneg (by exact_mod_cast A.count_nn _) (by positivity))

theorem split_read (m M : ℕ) :
    reading b f m =
      (∑ i ∈ range M, (contribution f (m+(i+1)):ℝ)/(b:ℝ)^(i+1)) +
      reading b f (m+M)/(b:ℝ)^M := by
  have hn := A.hb
  apply (A.sum m).unique
  rw [add_comm,← hasSum_nat_add_iff (k:=M)]
  apply ((A.sum (m+M)).div_const ((b:ℝ)^M)).congr_fun
  intro i
  rw [show m+(i+M+1)=m+M+(i+1) by omega,
    show i+M+1=i+1+M by omega,pow_add _ (i+1)]
  field_simp

theorem find_extra {m M : ℕ} (hm : 0 < m)
    (hs : (A.L:ℝ)*reading b f (m+M) < (b:ℝ)^M) :
    ∃ j ∈ Icc 1 M, contribution f j < contribution f (m+j) := by
  by_contra! h
  have he : (∑ i ∈ range M, (contribution f (m+(i+1)):ℝ)/(b:ℝ)^(i+1)) ≤
      ∑ i ∈ range M, (contribution f (0+(i+1)):ℝ)/(b:ℝ)^(i+1) := by
    refine sum_le_sum fun i hi => div_le_div_of_nonneg_right ?_ (by positivity)
    rw [zero_add]
    exact_mod_cast h (i+1) (mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩)
  have hn := A.hb
  have ht := A.gap hm
  rw [A.split_read m M,A.split_read 0 M] at ht
  have ha : (A.L:ℝ)* (reading b f (m+M)/(b:ℝ)^M) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
    exact hs
  linarith only [ht,ha,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) A.L),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.L)
      (div_nonneg (A.read_nn (0+M)) (show 0 ≤ (b:ℝ)^M by positivity))]

theorem majorize {m D : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : ℕ, ((m+(i+1)).divisors.card:ℝ) ≤ r*((i:ℝ)+1)^D) :
    reading b f m ≤ (A.C:ℝ)*r*price D := by
  refine hasSum_le (fun i => ?_) (A.sum m) ((price_sum D).mul_left _)
  have hb : (2:ℝ) ≤ b := by exact_mod_cast A.hb
  have hn := A.hb
  have h1 : (2:ℝ)^i ≤ (b:ℝ)^(i+1) :=
    (pow_le_pow_left₀ (by norm_num) hb _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := (A.count_le (m+(i+1))).trans (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (b:ℝ)^(i+1))).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans ?_
  rw [div_pow,one_pow]
  exact le_of_eq (by ring)

end LambertVariation.Sequence
