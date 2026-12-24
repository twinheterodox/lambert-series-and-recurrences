module

public import RareRepeats.LambertVariation.Interpret

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real Filter
open scoped Classical Topology

def slowPrice := ∑' i : ℕ, ((i:ℝ)+1)^152 * (3/4:ℝ)^i

theorem slow_sum :
    HasSum (fun i : ℕ => ((i:ℝ)+1)^152*(3/4:ℝ)^i) slowPrice := by
  have hh := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 152 (r:=(3/4:ℝ)) (by norm_num))
  apply Summable.hasSum
  apply (hh.mul_right (4/3)).congr
  intro i
  simp only [Nat.cast_add,Nat.cast_one,pow_succ (3/4:ℝ) i,mul_assoc,
    show (3/4:ℝ)*(4/3)=1 by norm_num,mul_one]

theorem Sequence.slow {b m : ℕ} {f : ℕ → ℤ} (A : Sequence b f)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : ℕ, ((m+(i+1)).divisors.card:ℝ) ≤
      r*((i:ℝ)+1)^152 * (3/2:ℝ)^i) :
    reading b f m ≤ (A.C:ℝ)*r*slowPrice := by
  refine hasSum_le (fun i => ?_) (A.sum m) (slow_sum.mul_left _)
  have hb : (2:ℝ) ≤ b := by exact_mod_cast A.hb
  have hn := A.hb
  have h1 : (2:ℝ)^i ≤ (b:ℝ)^(i+1) :=
    (pow_le_pow_left₀ (by norm_num) hb _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := (A.count_le (m+(i+1))).trans (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))
  refine (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (b:ℝ)^(i+1))).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans ?_
  rw [show (3/4:ℝ)=3/2/2 by norm_num,div_pow (3/2:ℝ) 2 i]
  simp only [div_eq_mul_inv,mul_assoc,le_refl]

namespace Sieve

def priceTag (N B K : ℕ) : ℝ :=
  96 * exp 2000 * (N:ℝ)^133 * (B:ℝ)^9 * ((K:ℝ)+3)^152

theorem time_shift (K i : ℕ) :
    ((K+1+(i+1):ℕ):ℝ)+1 ≤ ((K:ℝ)+3)*((i:ℝ)+1) := by
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) K]

def Cut (K D H : ℕ) (r : ℝ) :=
  ∀ i : ℕ, H < K+1+(i+1) →
    (r*(((K+1+(i+1):ℕ):ℝ)+1)^D)^9 ≤ (3/2:ℝ)^i

theorem cut_exists (K D : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ H : ℕ in atTop, Cut K D H r := by
  let c := (r*((K:ℝ)+3)^D)^9 * 2^(D*9)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (D*9)
    (by norm_num : (1:ℝ)<3/2)).const_mul c
  rw [mul_zero] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  filter_upwards [eventually_ge_atTop (m+K+3)] with H hh i hi
  have h := hm i (by omega)
  change c*((i:ℝ)^(D*9)/(3/2)^i) < 1 at h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have h2 := (time_shift K i).trans (mul_le_mul_of_nonneg_left
    (by linarith : (i:ℝ)+1 ≤ 2*i) (by positivity))
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 D) hr) 9) ?_
  unfold c at h
  rw [mul_pow _ _ D,← mul_assoc r,mul_pow _ _ 9,← pow_mul,mul_pow _ _ (D*9),← mul_assoc]
  exact h.le

end Sieve
end LambertVariation
