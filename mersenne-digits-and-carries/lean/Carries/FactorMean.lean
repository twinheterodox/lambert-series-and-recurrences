module
public import Carries.LogFactor

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical
namespace Sieve
variable {X p D : ℕ}

lemma geom_bound (hp : p.Prime) (L : ℕ) :
    ∑ i ∈ range L, 1/((p:ℝ)^(i+1)) ≤ 2*(1/p:ℝ) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh : (0:ℝ) < p := by linarith
  have he : 1/(p:ℝ) ≤ 1/2 := by gcongr
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ']
    have hx (i : ℕ) : 1/(p:ℝ)^(i+1+1) = 1/p * (1/(p:ℝ)^(i+1)) := by
      rw [pow_succ]; field_simp
    simp_rw [hx]
    rw [← mul_sum,Nat.zero_add,pow_one]
    linarith [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ 1/p),
      mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ 1/p)]

lemma part_cyl (hd : 0 < D) : Cyl D (part D hd) := (part_val hd).cyl hd

def exponent (D : ℕ) (hd : 0 < D) (p : ℕ) (u : Cut) :=
  ((part D hd u).factorization p : ℝ)

lemma exponent_cyl (hd : 0 < D) (p) : Cyl D (exponent D hd p) := by
  intro u v h
  rw [exponent,exponent,part_cyl hd h]

lemma exponent_sum (hd : 0 < D) (hp : p.Prime) (u : Cut) :
    exponent D hd p u =
      ∑ i ∈ range (D.factorization p), digit {v | Hits (p^(i+1)) v} u := by
  let n := part D hd u
  have hn : n ≠ 0 := (part_pos hd u).ne'
  have hm : n.factorization p ≤ D.factorization p :=
    ((Nat.factorization_le_iff_dvd hn hd.ne').mpr (part_dvd hd u)) p
  have ht : (range (D.factorization p)).filter (fun i => Hits (p^(i+1)) u) =
      range (n.factorization p) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨hi,h⟩
      have hdv := (hp.pow_dvd_iff_le_factorization hd.ne').mpr (Nat.succ_le_iff.mpr hi)
      exact (hp.pow_dvd_iff_le_factorization hn).mp ((part_iff hd hdv u).mpr h)
    intro hi
    have ha := hi.trans_le hm
    have hdv := (hp.pow_dvd_iff_le_factorization hd.ne').mpr (Nat.succ_le_iff.mpr ha)
    exact ⟨ha,(part_iff hd hdv u).mp ((hp.pow_dvd_iff_le_factorization hn).mpr hi)⟩
  trans ∑ i ∈ range (D.factorization p), if Hits (p^(i+1)) u then (1:ℝ) else 0
  · rw [sum_boole,ht,card_range]; rfl
  exact sum_congr rfl fun _ _ => by simp [digit]

lemma exponent_mean (hd : 0 < D) (hp : p.Prime) :
    (∫ u, exponent D hd p u ∂μ) ≤ 2*(1/p:ℝ) := by
  simp_rw [exponent_sum hd hp]
  rw [integral_finsetSum _ fun _ _ => integrable_digit (hits_meas _)]
  simp_rw [integral_digit (hits_meas _),hits_prob (pow_pos hp.pos _),Nat.cast_pow]
  exact geom_bound hp _

lemma log_mean (hx : 0 < X) (hd : 0 < D) (he : D.primeFactors = X.factorial.primeFactors) :
    (∫ u, Real.log (part D hd u) ∂μ) ≤ 4*Real.log X := by
  have hh (u : Cut) : Real.log (part D hd u) =
      ∑ p ∈ X.factorial.primeFactors, exponent D hd p u * Real.log p := by
    rw [← he]; exact log_of_dvd hd (part_dvd hd u)
  simp_rw [hh]
  rw [integral_finsetSum _ fun p _ => (cyl_int (exponent_cyl hd p) hd).mul_const _]
  simp_rw [integral_mul_const]
  apply le_trans _ (show 2*(∑ p ∈ X.factorial.primeFactors, 1/(p:ℝ) * Real.log p) ≤
    4*Real.log X by linarith [prime_sum hx])
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← mul_assoc]
  have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
  exact mul_le_mul_of_nonneg_right (exponent_mean hd hp')
    (Real.log_nonneg (by exact_mod_cast hp'.pos))

end Sieve

end Carries
