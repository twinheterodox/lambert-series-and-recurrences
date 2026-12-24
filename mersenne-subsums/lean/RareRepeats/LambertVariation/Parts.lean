module

public import RareRepeats.LambertVariation.Layout

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence.Layout
open Finset Real
open scoped Classical

variable {a N K H Z t i j n : ℕ} {U : Layout a N K H Z} {V : Assignment U.tab Z t}

theorem wheel_gcd (hn : U.Placed V n) (hi : i ∈ U.tab.rows) (j : ℕ) :
    (n+U.tab.s i j).gcd (U.F^2) = U.hub.h j :=
  U.hub.projection (U.unit.of_dvd_right (dvd_mul_right _ _)) hn.small
    ((U.shift i hi _).of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)) (Nat.ModEq.refl _)

theorem expand (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows) (j : ℕ) :
    (n+U.tab.s i j).gcd (U.W V) = U.hub.h j *
      (n+U.tab.s i j).gcd (U.train.size^2) *
      (n+U.tab.s i j).gcd (U.tab.size^2) *
      (n+U.tab.s i j).gcd (V.size^2) := by
  rw [W,split hv,root,split U.lc,split U.wc,wheel_gcd hn hi j]

def known (U : Layout a N K H Z) (i j : ℕ) :=
  U.hub.h j * U.train.step j * U.tab.total i j

theorem through (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows)
    (hj : j ∈ Icc 1 H) :
    (n+U.tab.s i j).gcd (U.W V) = U.known i j * V.factor i j := by
  have h : H ≤ width a N (K+1) H := by unfold width;omega
  have h1 := U.high
  rw [expand hv hn hi j,U.tab.early hn.labels hi hj,V.early hn.signal U.spread hi hj,
    U.train.early (by omega) ((mem_Icc.mp hj).2.trans h)
      (U.unit.of_dvd_right (dvd_mul_left _ _)) hn.early
      ((U.shift i hi j).of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2))]
  rfl

theorem guarded (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows)
    (hj : j ∈ Icc 1 H) :
    Guard ((n+U.tab.s i j).gcd (U.W V)) (U.W V) := by
  rw [through hv hn hi hj]
  exact guard_square (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (U.hub.divides (mem_Icc.mp hj).2) (U.train.steps j)) (U.tab.root i j)) (V.root hi j))

theorem early (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows)
    (hj : j ∈ Icc 1 K) : (n+U.tab.s i j).gcd (U.W V) =
      U.hub.h j * U.train.m j * U.tab.total i j := by
  have h1 := U.high
  have h2 := (mem_Icc.mp hj).2
  rw [through hv hn hi (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by omega⟩),known,
    Train.step,ite_eq_left hj,Assignment.factor,ite_eq_right (by omega),mul_one]

theorem signal (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows) :
    (n+U.tab.s i (K+1)).gcd (U.W V) = U.tab.p i * (a * V.v i) := by
  have h := U.high
  rw [through hv hn hi (mem_Icc.mpr ⟨by omega,h⟩),known,U.tab.single hi (mem_Icc.mpr ⟨le_rfl,h⟩)]
  have he : U.hub.h (K+1) = a := U.hub.atK
  rw [he]
  simp [Train.step,Assignment.factor,mul_assoc,mul_left_comm]

theorem middle (hv : U.fits V) (hn : U.Placed V n) (hi : i ∈ U.tab.rows)
    (hj : j ∈ Icc (K+2) H) :
    (n+U.tab.s i j).gcd (U.W V) = U.hub.h j * U.tab.p i := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  rw [through hv hn hi (mem_Icc.mpr ⟨by omega,h2⟩),known,
    U.tab.single hi (mem_Icc.mpr ⟨by omega,h2⟩),Train.step,
    ite_eq_right (by rw [mem_Icc];omega),mul_one,Assignment.factor,ite_eq_right (by omega),mul_one]

end LambertVariation.Congruence.Layout
