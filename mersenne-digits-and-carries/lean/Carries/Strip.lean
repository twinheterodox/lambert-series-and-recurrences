module
public import Carries.RareChange

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def strip (M E p : ℕ) := M * ordCompl[p] E

variable {M E p d J P K D : ℕ}

lemma strip_dvd (M E p) : strip M E p ∣ M*E :=
  Nat.mul_dvd_mul_left M (Nat.ordCompl_dvd E p)

lemma strip_pos (hm : 0 < M) (he : 0 < E) (p) : 0 < strip M E p :=
  Nat.mul_pos hm (Nat.ordCompl_pos p he.ne')

lemma strip_fact (hm : 0 < M) (he : 0 < E) (p) :
    (strip M E p).factorization p = M.factorization p := by
  rw [strip,Nat.factorization_mul hm.ne' (Nat.ordCompl_pos p he.ne').ne',
    Nat.factorization_ordCompl,Finsupp.add_apply,Finsupp.erase_same,add_zero]

lemma strip_other (hm : 0 < M) (he : 0 < E) {r : ℕ} (hr : r ≠ p) :
    (strip M E p).factorization r = (M*E).factorization r := by
  rw [strip,Nat.factorization_mul hm.ne' (Nat.ordCompl_pos p he.ne').ne',
    Nat.factorization_ordCompl,Nat.factorization_mul hm.ne' he.ne',
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.erase_ne hr]

lemma strip_alt (hm : 0 < M) (he : 0 < E) (hp : Nat.Prime p) (hd : d ∣ M*E) :
    d ∣ strip M E p ∨ p^(M.factorization p+1) ∣ d := by
  have hx := Nat.mul_pos hm he
  have hd' := Nat.pos_of_dvd_of_pos hd hx
  rw [hp.pow_dvd_iff_le_factorization hd'.ne']
  refine or_iff_not_imp_right.mpr fun h => ?_
  apply (Nat.factorization_le_iff_dvd hd'.ne' (strip_pos hm he p).ne').mp
  intro r
  by_cases hr : r = p
  · rw [hr,strip_fact hm he]; omega
  rw [strip_other hm he hr]
  exact (Nat.factorization_le_iff_dvd hd'.ne' hx.ne').mpr hd r

lemma gcd_strip (hm : 0 < M) (he : 0 < E) (hd : 0 < D) (p) :
    D.gcd (strip M E p) ∣ strip M D p := by
  have hg := Nat.gcd_pos_of_pos_left (strip M E p) hd
  apply (Nat.factorization_le_iff_dvd hg.ne' (strip_pos hm hd p).ne').mp
  intro r
  by_cases hr : r = p
  · have h := (Nat.factorization_le_iff_dvd hg.ne' (strip_pos hm he p).ne').mpr
      (Nat.gcd_dvd_right _ _) p
    rw [hr,strip_fact hm hd]
    rwa [strip_fact hm he] at h
  rw [strip_other hm hd hr]
  exact (Nat.factorization_le_iff_dvd hg.ne' (Nat.mul_pos hm hd).ne').mpr
    ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ M)) r

lemma strip_power (hp : Nat.Prime p) (K E : ℕ) (he : 0 < E) :
    K < p^((K.factorial).factorization p + 1) ∧
    ¬ p^((K.factorial).factorization p + 1) ∣ strip K.factorial E p := by
  have hm := Nat.factorial_pos K
  constructor
  · by_contra! h
    have := (hp.pow_dvd_iff_le_factorization hm.ne').mp
      (Nat.dvd_factorial (pow_pos hp.pos _) h)
    omega
  rw [hp.pow_dvd_iff_le_factorization (strip_pos hm he p).ne',strip_fact hm he]
  omega

end Carries
