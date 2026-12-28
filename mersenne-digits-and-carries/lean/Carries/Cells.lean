module
public import Carries.LogFactor

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical
namespace Sieve

def scale (X : ℕ) := (X.factorial^(X^8))^2
lemma scale_pos (X) : 0 < scale X := by
  have := Nat.factorial_pos X
  unfold scale; positivity

variable {X n D : ℕ}

lemma scale_primes (hx : 0 < X) : (scale X).primeFactors = X.factorial.primeFactors := by
  rw [scale,Nat.primeFactors_pow _ (by decide),Nat.primeFactors_pow _ (by positivity)]

lemma square_div (hx : 0 < X) (hn : n ∣ scale X) (hl : n ≤ X^8) : n*n ∣ scale X := by
  have hp := Nat.pos_of_dvd_of_pos hn (scale_pos _)
  have hs := Nat.primeFactors_mono hn (scale_pos _).ne'
  rw [scale_primes hx] at hs
  have hd := (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs).trans
    (Nat.prod_primeFactors_dvd _)
  rw [← sq]
  exact pow_dvd_pow_of_dvd ((Nat.dvd_prod_primeFactors_pow_self hp.ne').trans
    ((pow_dvd_pow_of_dvd hd n).trans (pow_dvd_pow _ hl))) _

def cell (D : ℕ) (hd : 0 < D) (n : ℕ) := {u | part D hd u = n}

lemma cell_val (hd : 0 < D) (n : ℕ) : Val D (· ∈ cell D hd n) := by
  intro u v h
  simp only [cell,Set.mem_ofPred_eq,part_val hd h]

lemma cell_prob (hd : 0 < D) (hn : n ∣ D) :
    μ.real (cell D hd n) = (Nat.totient (D/n):ℝ)/D := by
  have hc := (cell_val hd n).cyl hd
  rw [← integral_digit (hc.measurableSet hd),hc.digit.integral hd,mean,Nat.totient_div_of_dvd hn]
  congr 1
  have he (i : ℕ) (hi : i ∈ range D) : part D hd i = D.gcd i := by
    have : NeZero D := ⟨hd.ne'⟩
    rw [part,rep,map_natCast,ZMod.val_natCast_of_lt (mem_range.mp hi),Nat.gcd_comm]
  trans ∑ i ∈ range D, if D.gcd i = n then (1:ℝ) else 0
  · refine sum_congr rfl fun i hi => ?_
    simp [digit,cell,he i hi]
  rw [sum_boole]

def share (D : ℕ) := (Nat.totient D:ℝ)/D

lemma cell_exact (hx : 0 < X) (hn : n ∣ scale X) (hl : n ≤ X^8) :
    μ.real (cell (scale X) (scale_pos X) n) = share (scale X) * (n:ℝ)⁻¹ := by
  have hp := Nat.pos_of_dvd_of_pos hn (scale_pos _)
  have ht := Nat.totient_mul_of_dvd ((Nat.dvd_div_iff_mul_dvd hn).mpr (square_div hx hn hl))
  rw [Nat.mul_div_cancel' hn] at ht
  have hd := scale_pos X
  rw [cell_prob hd hn,share,ht,Nat.cast_mul]
  field_simp

lemma cell_small (hx : 0 < X) (hn : 0 < n) (hl : n ≤ X) :
    μ.real (cell (scale X) (scale_pos X) n) = share (scale X) * (n:ℝ)⁻¹ := by
  have h : n ∣ scale X := (Nat.dvd_factorial hn hl).trans
    ((dvd_pow_self X.factorial (show X^8 ≠ 0 by positivity)).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  exact cell_exact hx h (hl.trans (Nat.le_self_pow (by decide) _))

end Sieve

end Carries
