module
public import LargeBases.Sifting
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section
namespace NormalLambert
open Finset Real
open scoped Classical
noncomputable section

variable {Y T p : ℕ}

def primesTo (T : ℕ) := (Icc 1 T).filter Nat.Prime
def band (Y T : ℕ) := primesTo T \ primesTo Y

lemma mem_to : p ∈ primesTo T ↔ p.Prime ∧ p ≤ T := by
  simp only [primesTo,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

lemma mem_band : p ∈ band Y T ↔ p.Prime ∧ Y < p ∧ p ≤ T := by
  simp only [band,mem_sdiff,mem_to]
  grind

lemma band_card (Y T : ℕ) : (band Y T).card ≤ T := by
  have h : band Y T ⊆ Icc 1 T := fun i hi =>
    mem_Icc.mpr ⟨(mem_band.mp hi).1.pos,(mem_band.mp hi).2.2⟩
  simpa using card_le_card h

def weighted (P : Finset ℕ) := ∑ p ∈ P, log p / p

lemma weighted_lower {n : ℕ} (hn : 0 < n) :
    log (n:ℝ) ≤ 4 * weighted (primesTo (n+n)) := by
  let N := n+n
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : (n:ℝ) * log n ≤ log (Nat.factorial N) := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    norm_cast
    exact (Nat.pow_le_pow_left (Nat.le_succ n) n).trans
      ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)).trans Nat.factorial_mul_pow_le_factorial)
  have hprod := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  have hlog : log (Nat.factorial N) =
      ∑ p ∈ (Nat.factorial N).primeFactors, ((Nat.factorial N).factorization p:ℝ)*log p := by
    have he := congrArg (Nat.cast (R:=ℝ)) hprod
    push_cast at he
    rw [← he,log_prod]
    · simp only [log_pow]
    intro p hp
    have := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  have hs : (Nat.factorial N).primeFactors ⊆ primesTo N := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_to.mpr ⟨hp', (le_of_not_gt fun h => (hp'.factorization_pos_of_dvd (Nat.factorial_ne_zero _) hd).ne' (Nat.factorization_factorial_eq_zero_of_lt h))⟩
  apply le_of_mul_le_mul_left _ h0
  apply hl.trans
  rw [hlog]
  have hh : ∀ p ∈ primesTo N, 0 ≤ log p / p := by
    intro p hp
    have hpp := (mem_to.mp hp).1.pos
    exact div_nonneg (log_nonneg (by exact_mod_cast hpp)) (by positivity)
  calc
    _ ≤ ∑ p ∈ (Nat.factorial N).primeFactors, (n:ℝ) * (4 * (log p / p)) := by
      refine sum_le_sum fun p hp => ?_
      have h := (Nat.mem_primeFactors.mp hp).1
      have hpp := h.two_le
      have hN : (Nat.factorial N).factorization p * p ≤ 4*n := by
        have ht := (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mp
          (Nat.factorization_factorial_le_div_pred h N)
        have hu := Nat.mul_le_mul_left ((Nat.factorial N).factorization p)
          (show p ≤ 2*(p-1) by omega)
        unfold N at ht
        nlinarith only [ht,hu]
      have hr : ((Nat.factorial N).factorization p:ℝ) * p ≤ 4*n := by exact_mod_cast hN
      have hx : 0 < (p:ℝ) := by positivity
      have hy : 0 ≤ log p := log_nonneg (by exact_mod_cast h.pos)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hr hy]
    _ ≤ (n:ℝ) * (4 * weighted (primesTo N)) := by
      rw [weighted,mul_sum,mul_sum]
      apply sum_le_sum_of_subset_of_nonneg hs
      intro p hp _
      have := hh p hp
      positivity

lemma band_lower (hy : 2 ≤ Y) :
    1/8 ≤ ∑ p ∈ band Y (Y^33), (p:ℝ)⁻¹ := by
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast hy
  have yl := log_pos hy'
  have h1 : weighted (primesTo Y) ≤ 2*log Y :=
    E257.Sieve.weighted_primes (fun _ h => (mem_to.mp h).1) (by omega)
      (fun _ h => (mem_to.mp h).2)
  have h2 := weighted_lower (n:=Y^32) (by positivity)
  rw [Nat.cast_pow, log_pow] at h2
  have hz : Y^32+Y^32 ≤ Y^33 := by rw [pow_succ Y 32,← mul_two]; exact Nat.mul_le_mul_left _ hy
  have hsub : primesTo Y ⊆ primesTo (Y^33) := fun p hp => mem_to.mpr
    ⟨(mem_to.mp hp).1,(mem_to.mp hp).2.trans (Nat.le_self_pow (by decide) Y)⟩
  have h3 : weighted (primesTo (Y^32+Y^32)) ≤ weighted (primesTo (Y^33)) := by
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => mem_to.mpr
      ⟨(mem_to.mp hp).1,(mem_to.mp hp).2.trans hz⟩) ?_
    intro p hp _
    exact div_nonneg (log_nonneg (by exact_mod_cast (mem_to.mp hp).1.pos)) (by positivity)
  have h4 : weighted (band Y (Y^33)) + weighted (primesTo Y) = weighted (primesTo (Y^33)) :=
    sum_sdiff hsub
  have hu : weighted (band Y (Y^33)) ≤
      (33 * log Y) * ∑ p ∈ band Y (Y^33), (p:ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have h := mem_band.mp hp
    have hp' := h.1.pos
    have hl := log_le_log (by positivity : 0 < (p:ℝ))
      (show (p:ℝ) ≤ (Y:ℝ)^33 by exact_mod_cast h.2.2)
    rw [log_pow] at hl
    norm_num at hl
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  norm_num at h2
  apply le_of_mul_le_mul_left _ yl
  linarith

lemma many_bands (hy : 2 ≤ Y) (r : ℕ) :
    (r:ℝ)/8 ≤ ∑ p ∈ band Y (Y^(33^r)), (p:ℝ)⁻¹ := by
  induction r with
  | zero => simp [band]
  | succ r ih =>
    let Z := Y^(33^r)
    have hZ : Y ≤ Z := Nat.le_self_pow (by positivity) _
    have hU : Z ≤ Z^33 := Nat.le_self_pow (by decide) _
    have hd : Disjoint (band Y Z) (band Z (Z^33)) := by
      rw [disjoint_left]
      exact fun _ h g => (mem_band.mp g).2.1.not_ge (mem_band.mp h).2.2
    have he : band Y (Z^33) = band Y Z ∪ band Z (Z^33) := by
      ext p
      simp only [mem_union,mem_band]
      grind
    rw [pow_succ 33 r,pow_mul,he,sum_union hd,Nat.cast_succ]
    have hl := band_lower (hy.trans hZ)
    change (r:ℝ)/8 ≤ ∑ p ∈ band Y Z, (p:ℝ)⁻¹ at ih
    linarith

end
end NormalLambert
