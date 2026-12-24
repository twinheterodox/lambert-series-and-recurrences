module

public import PrimeWords.Expansion

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type} {χ : ℕ → Option α} {b C R : ℕ} {f : ℕ → ℤ}

def ordered (χ : ℕ → Option α) (b : ℕ) (x : List α) :=
  lambert b (layerWeight χ x)

open scoped Classical

theorem ordered_hasSum (hb : 2 ≤ b) (χ : ℕ → Option α) (x : List α) :
    HasSum (fun m : ℕ => if layer χ x m then 1 / ((b:ℝ)^m-1) else 0)
      (ordered χ b x) := by
  have hl (m) : |layerWeight χ x m| ≤ (↑(1:ℕ):ℤ) := by
    unfold layerWeight; split <;> simp
  apply (expansion hb hl).1.hasSum.congr_fun
  intro m
  by_cases h : layer χ x m <;> simp [layerWeight,h]

theorem ordered_formula (hb : 2 ≤ b) (χ : ℕ → Option α) (x : List α) :
    ordered χ b x =
      ∑' m : ℕ, if layer χ x m then 1 / ((b:ℝ)^m-1) else 0 := by
  exact (ordered_hasSum hb χ x).tsum_eq.symm

theorem ordered_sum [DecidableEq α] (hb : 2 ≤ b) (χ : ℕ → Option α) (x : List α) :
    HasSum (fun i : ℕ => (hits (word χ (i+1).primeFactors) x:ℝ) / (b:ℝ)^(i+1))
      (ordered χ b x) := by
  have hl (m) : |layerWeight χ x m| ≤ (↑(1:ℕ):ℤ) := by
    unfold layerWeight;split <;> simp
  apply (expansion hb hl).2.congr_fun
  intro i
  rw [layer_digits _ _ (by omega),Int.cast_natCast]

theorem digit_sum [DecidableEq α] (hb : 2 ≤ b) (χ : ℕ → Option α) (w : Weights α)
    (hf : Sparse f R C) :
    HasSum (fun i : ℕ => (w.digit χ f (i+1):ℝ) / (b:ℝ)^(i+1))
      ((∑ x ∈ w.I, (w.c x:ℝ)*ordered χ b x)+lambert b f) := by
  have hw := hasSum_sum (s:=w.I) (fun x _ => (ordered_sum hb χ x).mul_left (w.c x:ℝ))
  simpa only [Weights.digit,Weights.poly,Int.cast_add,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,add_div,sum_div,mul_div_assoc] using hw.add (expansion hb hf.weight).2

def multiple (D : ℤ) (f : ℕ → ℤ) (n : ℕ) := D*f n

theorem Sparse.multiple_of (h : Sparse f R C) (D : ℤ) :
    Sparse (multiple D f) R (D.natAbs*C) := by
  have hi (e) (he : multiple D f e ≠ 0) : f e ≠ 0 := fun g => he (by simp [multiple,g])
  refine ⟨fun e he => h.composite _ (hi _ he),fun e he => h.order _ (hi _ he),
    fun e => ?_,fun p hp => (h.finite p hp).subset fun e he => ⟨he.1,hi e he.2⟩⟩
  rw [multiple,abs_mul,Nat.cast_mul,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (h.weight _) (abs_nonneg _)

theorem lambert_mul (D : ℤ) (b : ℕ) (f : ℕ → ℤ) :
    lambert b (multiple D f) = (D:ℝ)*lambert b f := by
  simp only [lambert,multiple,Int.cast_mul,mul_div_assoc,tsum_mul_left]

theorem lambert_finite (b : ℕ) (h : (Function.support f).Finite) :
    ∃ r : ℚ, lambert b f = r := by
  refine ⟨∑ m ∈ h.toFinset, (f m:ℚ)/((b:ℚ)^m-1),?_⟩
  unfold lambert
  rw [tsum_eq_sum (s:=h.toFinset)]
  · push_cast
    rfl
  intro m hm
  have he : f m = 0 := by
    by_contra hn
    exact hm (h.mem_toFinset.mpr hn)
  simp [he]

theorem denominators {ι : Type} (I : Finset ι) (q : ι → ℚ) :
    ∃ (D : ℤ) (z : ι → ℤ), D ≠ 0 ∧ ∀ i ∈ I, (z i:ℝ) = (D:ℝ)*(q i:ℝ) := by
  let d := fun i => (q i).den
  refine ⟨↑(∏ i ∈ I, d i),fun i => ↑(∏ j ∈ I.erase i, d j)*(q i).num,
    Int.ofNat_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _),fun i hi => ?_⟩
  rw [← prod_erase_mul I d hi,Rat.cast_def]
  have hn : ((q i).den:ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  unfold d
  push_cast
  field_simp


/-- Rationality criterion for adjoining a signed composite support. -/
theorem finite_joint [Finite α] (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (I : Finset (List α)) (q : List α → ℚ) (hn : ∀ x ∈ I, x ≠ []) :
    (∃ r : ℚ, (∑ x ∈ I, (q x:ℝ)*ordered χ b x)+lambert b f = r) ↔
      (∀ x ∈ I, q x = 0) ∧ (Function.support f).Finite := by
  classical
  constructor
  · rintro ⟨r,hr⟩
    let p (x : List α) := if x = [] then r else q x
    obtain ⟨D,z,hD,hz⟩ := denominators (insert [] I) p
    have hz₀ : (z []:ℝ) = D*(r:ℝ) := by simpa [p] using hz [] (mem_insert_self ..)
    have hz' (x) (hx : x ∈ I) : (z x:ℝ) = D*(q x:ℝ) := by
      simpa [p,hn x hx] using hz x (mem_insert_of_mem hx)
    have nz : (D:ℝ) ≠ 0 := by exact_mod_cast hD
    have hziff (x) (hx : x ∈ I) : z x = 0 ↔ q x = 0 := by
      rw [← Int.cast_eq_zero (α:=ℝ),hz' _ hx]
      simp [nz]
    let w : Weights α := ⟨I.filter (fun x => z x ≠ 0),z⟩
    have hs : (∑ x ∈ w.I, (w.c x:ℝ)*ordered χ b x)+lambert b (multiple D f) = (z []:ℝ) := by
      have he : ∑ x ∈ w.I, (w.c x:ℝ)*ordered χ b x = ∑ x ∈ I, (z x:ℝ)*ordered χ b x :=
        sum_filter_of_ne fun x _ h hz => h (by simp [w,hz])
      rw [he,lambert_mul,hz₀,← hr,mul_add,mul_sum]
      apply congrArg (· + _)
      refine sum_congr rfl fun x hx => ?_
      rw [hz' _ hx,mul_assoc]
    have hh := hf.multiple_of D
    have hv := digit_sum hb χ w hh
    rw [hs] at hv
    have hwh : Whole b (w.digit χ (multiple D f)) := ⟨_,hv⟩
    obtain ⟨hi,ht⟩ := Weights.rigidity hb hc hh
      (fun x hx => hn x (mem_filter.mp hx).1) (fun x hx => by have ht := mem_filter.mp (show x ∈ I.filter (fun x => z x ≠ 0) from hx);exact ht.2)
      (hwh.tails hb)
    refine ⟨fun x hx => (hziff _ hx).mp (by
      by_contra he
      have hm : x ∈ w.I := mem_filter.mpr ⟨hx,he⟩
      rw [hi] at hm
      exact notMem_empty _ hm),ht.subset ?_⟩
    intro m hm
    exact mul_ne_zero hD hm
  · rintro ⟨hq,hf'⟩
    rw [sum_eq_zero (fun x hx => by simp [hq _ hx]),zero_add]
    exact lambert_finite b hf'

end PrimeWords
