module

public import RareRepeats.LambertVariation.Delayed

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

/-- A reading starts at the quotient by its label. -/
structure Row (P : Schedule) (i : ℕ) where
  mem : i ∈ P.rows
  label : ℕ
  start : ℕ
  pos : 0 < label
  short : start ≤ P.R
  affine : ∀ j, P.s i j = start + j*label

namespace Row
variable {P : Schedule} {i a n b B H K D : ℕ} {r : ℝ} {f : ℕ → ℤ} (Y : Row P i)

def m (n : ℕ) := (n+Y.start)/Y.label

def g (_ : Row P i) (a j : ℕ) := (a+P.s i j).gcd P.W

theorem identity (hd : Y.label ∣ n+Y.start) (j : ℕ) :
    (Y.m n+j)*Y.label = n+P.s i j := by
  rw [m,add_mul,Nat.div_mul_cancel hd,Y.affine,add_assoc]

theorem shorter (hn : n ∈ (P.sample a).pool) : Y.m n ≤ 2*P.R := by
  refine (Nat.div_le_self _ _).trans ?_
  have hx : n < P.R := ((P.sample a).mem.mp hn).1
  have := Y.short
  omega

theorem finish (A : Sequence b f) (hB : 0 < B) (hH : P.R ≤ P.H) (hc : Cut K D H r)
    (he : ∀ j, K+1 < j → j ≤ P.R →
      ((Y.g a j).divisors.card:ℝ) ≤ B*((j:ℝ)+1)^2 ∨
        H < j ∧ ((Y.g a j).divisors.card:ℝ) ≤ r*((j:ℝ)+1)^D)
    (hn : n ∈ (P.sample a).pool) (hg : ¬P.Excess a n) (hd : Y.label ∣ n+Y.start) :
    reading b f (Y.m n+(K+1)) ≤ (A.C:ℝ) * priceTag P.N B K * slowPrice := by
  refine A.slow (by unfold priceTag;positivity) ?_
  intro l
  rw [add_assoc]
  let j := K+1+(l+1)
  by_cases hj : j ≤ P.R
  · have hh := P.load hn hg Y.mem (j:=j) (mem_Icc.mpr ⟨by unfold j;omega,hj.trans hH⟩)
    have h1 : Y.m n+j ∣ n+P.s i j := ⟨Y.label,(Y.identity hd j).symm⟩
    have h2 : n+P.s i j ≠ 0 := by
      rw [← Y.identity hd j]
      have := Y.pos
      unfold j
      positivity
    have h3 := card_le_card (Nat.divisors_subset_of_dvd h2 h1)
    have h4 := cheap hc hB (i:=l) rfl (he j (by unfold j;omega) hj)
    exact le_trans (by exact_mod_cast h3) (hh.trans (delayed _ rfl h4))
  · have h1 := Y.shorter hn
    have h2 : ((Y.m n+j).divisors.card:ℝ) ≤ 3*((j:ℝ)+1) := by
      exact_mod_cast (Nat.card_divisors_le_self _).trans
        (by omega : Y.m n+j ≤ 3*(j+1))
    refine h2.trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by unfold priceTag;positivity)
      (one_le_pow₀ (by norm_num)))
    have h3 := mul_le_mul_of_nonneg_left (time_shift K l) (by norm_num : (0:ℝ) ≤ 3)
    rw [← mul_assoc] at h3
    exact h3.trans (mul_le_mul (price_lb P.pos hB K)
      (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide : 152 ≠ 0))
      (by positivity) (by unfold priceTag;positivity))

end Row
end LambertVariation.Sieve
