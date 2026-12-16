module

public import PrimeWords.Digits
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


def Whole (b : ℕ) (a : ℕ → ℤ) :=
  ∃ z : ℤ, HasSum (fun j : ℕ => (a (j+1):ℝ) / (b:ℝ)^(j+1)) (z:ℝ)

def AllWhole (b : ℕ) (a : ℕ → ℤ) := ∀ n : ℕ, Whole b (fun k => a (n+k))

variable {s b K : ℕ} {a : ℕ → ℤ}

theorem Whole.tails (h : Whole b a) (hb : 2 ≤ b) : AllWhole b a := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    have hn : (b:ℝ) ≠ 0 := by positivity
    refine ⟨b*z-a (n+1),?_⟩
    have h' := hz.mul_left (b:ℝ)
    have h'' := (hasSum_nat_add_iff (k:=1) (g:=↑(↑b*z-a (n+1):ℤ))
      (f:=fun j : ℕ => (b:ℝ)*((a (n+(j+1)):ℝ) / (b:ℝ)^(j+1)))).mpr (by
        have hdiv (x : ℝ) : (b:ℝ)*(x/b) = x := by field_simp
        simpa [hdiv] using h')
    apply h''.congr_fun
    intro j
    rw [show n+(j+1+1) = n+1+(j+1) by omega,pow_succ _ (j+1)]
    field_simp

def weighted (ε : Fin s → ℤ) (m : Fin s → ℕ) (a : ℕ → ℤ) (k : ℕ) :=
  ∑ i, ε i * a (m i+k)

theorem AllWhole.weighted_diff (h : AllWhole b a)
    (ε : Fin s → ℤ) (m m' : Fin s → ℕ) :
    Whole b (fun k => weighted ε m a k - weighted ε m' a k) := by
  choose z hz using h
  have hsum (m : Fin s → ℕ) :
      HasSum (fun j : ℕ => (weighted ε m a (j+1):ℝ) / (b:ℝ)^(j+1))
        (↑(∑ i, ε i*z (m i):ℤ):ℝ) := by
    simpa only [weighted,Int.cast_sum,Int.cast_mul,Finset.sum_div,mul_div_assoc] using
      (hasSum_sum (s:=univ) (fun i _ => (hz (m i)).mul_left (ε i:ℝ)))
  refine ⟨(∑ i, ε i*z (m i))-(∑ i, ε i*z (m' i)),?_⟩
  simpa only [Int.cast_sub,sub_div] using (hsum m).sub (hsum m')

theorem Whole.shift (h : Whole b a) (hb : 2 ≤ b)
    (hz : ∀ k, 0 < k → k ≤ K → a k = 0) :
    ∃ z : ℤ, HasSum (fun j : ℕ => (a (K+1+j):ℝ) / (b:ℝ)^j)
      ((b:ℝ)^(K+1)*z) := by
  obtain ⟨z,ht⟩ := h
  have hn : (b:ℝ) ≠ 0 := by positivity
  have he : ∑ i ∈ range K, (a (i+1):ℝ) / (b:ℝ)^(i+1) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [hz _ (by omega) (mem_range.mp hi)]
  have hw := (hasSum_nat_add_iff (k:=K) (g:=(z:ℝ))
    (f:=fun j : ℕ => (a (j+1):ℝ) / (b:ℝ)^(j+1))).mpr (by rwa [he,add_zero])
  refine ⟨z,?_⟩
  apply (hw.mul_left ((b:ℝ)^(K+1))).congr_fun
  intro j
  rw [show j+K+1 = K+1+j by omega, pow_add (b:ℝ) (K+1)]
  field_simp

def price (D : ℕ) := ∑' j : ℕ, ((j:ℝ)+1)^D * (1/2:ℝ)^j

theorem price_nn (D : ℕ) : 0 ≤ price D := tsum_nonneg (by intro;positivity)

theorem price_sum (D : ℕ) :
    HasSum (fun j : ℕ => ((j:ℝ)+1)^D*(1/2:ℝ)^j) (price D) := by
  have hh := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one D (r:=(1/2:ℝ)) (by norm_num))
  apply Summable.hasSum
  apply (hh.mul_right 2).congr
  intro j
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  ring


theorem Whole.close (h : Whole b a) (hb : 2 ≤ b)
    (hz : ∀ k, 0 < k → k ≤ K → a k = 0) {y : ℤ} {U V D : ℕ}
    (herr : ∀ j : ℕ, |a (K+1+j) - (if j = 0 then y else 0)| ≤
      (((if j = 0 then U else 0)+V*(j+1)^D:ℕ):ℤ)) :
    ∃ z : ℤ, |(b:ℝ)^(K+1)*z - (y:ℝ)| ≤ U+(V:ℝ)*price D := by
  obtain ⟨z,hz'⟩ := h.shift hb hz
  have hh := hz'.sub (hasSum_ite_eq 0 (y:ℝ))
  have hg := (hasSum_ite_eq 0 (U:ℝ)).add ((price_sum D).mul_left (V:ℝ))
  refine ⟨z,?_⟩
  rw [← hh.tsum_eq,← hg.tsum_eq,← Real.norm_eq_abs]
  have ha : Summable (fun j : ℕ => ‖(a (K+1+j):ℝ) / (b:ℝ)^j -
      (if j = 0 then (y:ℝ) else 0)‖) := by simpa only [Real.norm_eq_abs] using hh.summable.abs
  apply (norm_tsum_le_tsum_norm ha).trans
  refine ha.tsum_le_tsum (fun j => ?_) hg.summable
  rw [Real.norm_eq_abs]
  have he : |(a (K+1+j):ℝ) - (if j = 0 then (y:ℝ) else 0)| ≤
      (if j = 0 then (U:ℝ) else 0)+(V:ℝ)*((j:ℝ)+1)^D := by
    split <;> rename_i hj <;> have h' := herr j <;> simp only [hj,↓reduceIte] at h' ⊢ <;>
      exact_mod_cast h'
  by_cases hj : j = 0
  · simpa [hj] using he
  simp only [hj,↓reduceIte,sub_zero,zero_add] at he ⊢
  rw [abs_div,abs_of_pos (by positivity : 0 < (b:ℝ)^j),div_eq_mul_inv,← inv_pow,← mul_assoc]
  have hr : (b:ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hb))
  exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by positivity)

end PrimeWords
