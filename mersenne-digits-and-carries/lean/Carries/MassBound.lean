module
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Carries.FactorMean
public import Carries.Cells

@[expose] public section
noncomputable section
namespace Carries
open Filter Topology Finset MeasureTheory
open scoped Classical

def H (X : ℕ) : ℝ := _root_.harmonic X

lemma H_eq (X) : H X = ∑ m ∈ Icc 1 X, (m:ℝ)⁻¹ := by
  simp only [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

lemma H_nn (X) : 0 ≤ H X := by
  rw [H_eq]; exact sum_nonneg fun _ _ => by positivity

lemma H_one {X} (hx : 0 < X) : 1 ≤ H X := by
  rw [H_eq]
  simpa using single_le_sum (f := fun m : ℕ => (m:ℝ)⁻¹) (s := Icc 1 X)
    (fun _ _ => by positivity) (show 1 ∈ Icc 1 X from mem_Icc.mpr ⟨le_rfl,hx⟩)

namespace Sieve
variable {X : ℕ}

lemma mass_bound (hx : 1 < X) :
    1/2 ≤ share (scale X) * H (X^8) := by
  let D := scale X
  have hd : 0 < D := scale_pos X
  have ht : 0 < X := by omega
  let E := {u | X^8 < part D hd u}
  have he : Cyl D (· ∈ E) := by
    intro u v h
    simp only [E,Set.mem_ofPred_eq,part_cyl hd h]
  have hm := he.measurableSet hd
  have hf : Cyl D (fun u => Real.log (part D hd u)) := by
    intro u v h
    simp only [part_cyl hd h]
  have hl : 8*Real.log X * μ.real E ≤ 4*Real.log X := by
    rw [← integral_digit hm,← integral_const_mul]
    apply le_trans _ (log_mean ht hd (scale_primes ht))
    apply integral_mono ((integrable_digit hm).const_mul _) (cyl_int hf hd)
    intro u
    change _ * digit E u ≤ Real.log (part D hd u)
    rw [digit]
    split
    · next hu =>
        change X^8 < part D hd u at hu
        have hb := Real.log_le_log (show (0:ℝ) < (X:ℝ)^8 by positivity)
          (show (X:ℝ)^8 ≤ (part D hd u:ℝ) by exact_mod_cast hu.le)
        rw [Real.log_pow] at hb
        simpa using hb
    · simpa using Real.log_nonneg (show (1:ℝ) ≤ part D hd u by exact_mod_cast part_pos hd u)
  have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hq : μ.real E ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  calc
    1/2 ≤ μ.real Eᶜ := by rw [measureReal_compl hm,probReal_univ]; linarith
    _ ≤ μ.real (⋃ n ∈ Icc 1 (X^8), cell D hd n) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro u hu
      change ¬X^8 < part D hd u at hu
      exact Set.mem_iUnion₂.mpr ⟨part D hd u,mem_Icc.mpr ⟨part_pos hd u,le_of_not_gt hu⟩,rfl⟩
    _ ≤ ∑ n ∈ Icc 1 (X^8), μ.real (cell D hd n) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
      rw [H_eq,mul_sum]
      refine sum_le_sum fun n hn => ?_
      by_cases h : n ∣ D
      · exact (cell_exact ht h (mem_Icc.mp hn).2).le
      have he' : cell D hd n = ∅ := Set.eq_empty_of_forall_notMem fun u hu =>
        h ((show part D hd u = n from hu) ▸ part_dvd hd u)
      rw [he',measureReal_empty,share]
      positivity

lemma H_bound (hx : 0 < X) : H ((2*X)^8) ≤ 17*H X := by
  have hb := harmonic_le_one_add_log ((2*X)^8)
  have hl : Real.log ↑(X+1) ≤ H X := log_add_one_le_harmonic X
  have hp := (Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ ↑(X+1:ℕ) by exact_mod_cast (show 2 ≤ X+1 by omega))).trans hl
  have hq := (Real.log_le_log (show (0:ℝ)<X by positivity)
    (show (X:ℝ) ≤ ↑(X+1:ℕ) by gcongr; omega)).trans hl
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Real.log_mul (by norm_num) (by positivity)] at hb
  norm_num only [Nat.cast_ofNat] at hb
  apply le_trans hb
  linarith [H_one hx]

lemma share_bound (hx : 0 < X) : 1 ≤ 34*share (scale (2*X))*H X := by
  have hp : 0 ≤ share (scale (2*X)) := by unfold share; positivity
  linarith [mass_bound (show 1 < 2*X by omega),mul_le_mul_of_nonneg_left (H_bound hx) hp]

end Sieve
end Carries
