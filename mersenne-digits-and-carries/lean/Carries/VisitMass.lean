module
public import Carries.Fourth
public import Carries.Third

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {D B : ℕ} {C : ℝ} {h : Cut → ℕ}

lemma support_mass {f : Cut → ℝ} (hf : Cyl D f) (hd : 0 < D)
    (hc : 0 < C) (ht : 1 ≤ ∫ u, f u ∂μ)
    (hs : (∫ u, f u ^ 2 ∂μ) ≤ moment C (∫ u, f u ∂μ)) :
    (1/(C+2))^2 ≤ μ.real {u | f u ≠ 0} := by
  let t := ∫ u, f u ∂μ
  have hp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let A := {u | f u ≠ 0}
  have ha : Cyl D (· ∈ A) := by intro u v he; simp only [A,Set.mem_ofPred_eq,hf he]
  have hx : (∫ u, digit A u ^ 2 ∂μ) ≤ (Real.sqrt (μ.real A))^2 := by
    rw [Real.sq_sqrt measureReal_nonneg,← integral_digit (ha.measurableSet hd)]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun u => by
      by_cases hu : u ∈ A <;> simp [digit,hu]))
  have h1 : (∫ u, f u ^ 2 ∂μ) ≤ ((C+2)*t)^2 := by
    have hsqrt := Real.sqrt_le_self_iff.mpr (Or.inr ht)
    apply (hs.trans (moment_sq hc.le hp.le)).trans
    apply pow_le_pow_left₀ (by positivity)
    change Real.sqrt t ≤ t at hsqrt
    linarith
  have h2 := cyl_cs hd hf ha.digit h1 hx (by positivity) (by positivity)
  have he : (fun u => f u * digit A u) = f := by
    funext u
    by_cases hu : f u = 0 <;> simp [digit,A,hu]
  rw [he] at h2
  have h3 : 1/(C+2) ≤ Real.sqrt (μ.real A) := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ hp
    change t ≤ _ at h2
    linarith
  exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (Real.sq_sqrt measureReal_nonneg)

def rightHit (h : Cut → ℕ) := {u : Cut | ∃ n : ℕ, 0 < n ∧ n ≤ h (u+n)}

lemma Val.neg (hh : Val D h) (u) : h (-u) = h u := by
  apply hh; intro d _; simp [Hits]

lemma reflected (hh : Val D h) (B : ℕ) :
    {u | visits B h u ≠ 0} ⊆ rightHit h ∪ (fun u : Cut => -(u+1)) ⁻¹' rightHit h := by
  intro u hu
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show visits B h u ≠ 0 from hu)
  have he : inside j (h (u+j)) := by by_contra hn; simp [hn] at hj
  unfold inside at he
  by_cases hp : 0 < j
  · left
    refine ⟨j.toNat,by omega,?_⟩
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hp.le]
    omega
  right
  refine ⟨(1-j).toNat,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub,Int.cast_one,
    show -(u+1)+(1-j) = -(u+j) by ring,hh.neg]
  omega

end Carries
