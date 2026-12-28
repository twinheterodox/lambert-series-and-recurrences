module
public import Carries.Rationals

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

def inside (j : ℤ) (r : ℕ) := -(r:ℤ) < j ∧ j ≤ (r:ℤ)

def radius (D : ℕ) (h : Cut → ℕ) (d : ℕ) : ℝ :=
  if d ∣ D then (h ((D/d:ℕ):Cut) : ℝ) / D else 0

def visits (B : ℕ) (h : Cut → ℕ) (u : Cut) : ℝ :=
  ∑ j ∈ Ioc (-(B:ℤ)) B, if inside j (h (u+j)) then 1 else 0

variable {h : Cut → ℕ} {D B m : ℕ} {x : ℝ}

lemma grid_test (hd : 0 < D) (hl : m < D*x) (hu : D*x < m+1) (j : ℤ) (r : ℕ) :
    |x - (center D ((m:ℤ)+j) : ℝ)| < (r:ℝ)/D ↔ inside j r := by
  have hd' : 0 < (D:ℝ) := by positivity
  rw [center,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Int.cast_add,Int.cast_natCast]
  rw [sub_div' hd'.ne',abs_div,abs_of_pos hd',div_lt_div_iff_of_pos_right hd',abs_lt]
  constructor
  · rintro ⟨a,b⟩
    have hl' : -(r:ℝ) < j := by linarith
    have hu' : (j:ℝ) < r+1 := by linarith
    exact ⟨by exact_mod_cast hl',Int.lt_add_one_iff.mp (by exact_mod_cast hu')⟩
  · rintro ⟨a,b⟩
    have hl' : -(r:ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt a
    have hu' : (j:ℝ) ≤ r := by exact_mod_cast b
    constructor <;> linarith

lemma Val.radius_eq (hh : Val D h) (hd : 0 < D) (n : ℤ) :
    radius D h (center D n).den = (h n : ℝ)/D := by
  rw [radius,ite_eq_left (center_dvd hd n),center_den hd,
    Nat.div_div_self (by exact_mod_cast Int.gcd_dvd_left (D:ℤ) n) hd.ne',hh.gcd hd n]

lemma Val.cell (hh : Val D h) (hd : 0 < D) (hb : ∀ u, h u ≤ B)
    (hl : m < D*x) (hu : D*x < m+1) :
    visits B h m = BallCount D (radius D h) x := by
  let g := fun j : ℤ => center D ((m:ℤ)+j)
  let s := (Ioc (-(B:ℤ)) B).filter fun j => inside j (h ((m:Cut)+j))
  have hi : Function.Injective g := by
    intro i j h
    simpa only [g,center,div_left_inj₀ (show (D:ℚ) ≠ 0 by positivity),
      Int.cast_inj,add_right_inj] using h
  have eq (j : ℤ) :
      |x - (g j:ℝ)| < radius D h (g j).den ↔ inside j (h ((m:Cut)+j)) := by
    unfold g
    rw [hh.radius_eq hd,grid_test hd hl hu,
      Int.cast_add,Int.cast_natCast]
  have he : {r : ℚ | r.den ≤ D ∧ |x - (r:ℝ)| < radius D h r.den} = g '' (s : Set ℤ) := by
    ext r
    constructor
    · rintro ⟨_,hr⟩
      have hdv : r.den ∣ D := by
        by_contra ha
        rw [radius,ite_eq_right ha] at hr
        exact (abs_nonneg _).not_gt hr
      obtain ⟨n,hn⟩ := center_surj hd r hdv
      let j := n - (m:ℤ)
      have hj : g j = r := by simp [g,j,hn]
      rw [← hj] at hr
      have hi' := (eq j).mp hr
      have hh' : (h ((m:Cut)+j) : ℤ) ≤ B := by exact_mod_cast hb _
      exact ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_lt (neg_le_neg hh') hi'.1,hi'.2.trans hh'⟩,hi'⟩,hj⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Nat.le_of_dvd hd (center_dvd hd _),(eq j).mpr (mem_filter.mp hj).2⟩
  rw [BallCount,he,Set.ncard_image_of_injective _ hi,Set.ncard_coe_finset]
  simp [visits,s,sum_boole]

end Carries
