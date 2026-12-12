module

public import Mersenne.Origin
public import QZeta3.LocalDeterminants

@[expose] public section
noncomputable section
namespace Mersenne
open QZeta3.Mix Finset Polynomial
set_option linter.concreteInstances false
variable [Weights]

local notation "t" => (RatFunc.X : RatFunc ℂ)
local notation "R₀" => (regularAt (0:ℂ))

theorem moment_regular (K k : ℕ) : Lpoly t (X^k /ₘ F t K) ∈ R₀ := by
  unfold Lpoly
  apply (R₀).sum_mem
  intro i _
  apply (R₀).mul_mem
  · apply quotient_coeff_mem_subring (R₀) t (base_mem_regularAt 0) K (X^k) _ i
    intro n
    rw [coeff_X_pow]
    split
    · exact (R₀).one_mem
    exact (R₀).zero_mem
  by_cases hi : i = 0
  · rw [hi,mu,ite_eq_left rfl];exact (R₀).zero_mem
  exact mu_mem_regularAt_of_pow_ne_one (0:ℂ) i (by simp [hi])

theorem linear_regular (K i j : ℕ) :
    t^(row K i+row K j)*mLin t K (i+j) ∈ R₀ := by
  rw [mLin,mul_neg,mul_sum]
  exact (R₀).neg_mem ((R₀).sum_mem fun _ ha ↦ scaled_residue ha i j)

theorem constant_regular (K i j : ℕ) :
    t^(row K i+row K j)*mConst t K (i+j) ∈ R₀ := by
  rw [mConst,mul_add,mul_sum]
  refine (R₀).add_mem ((R₀).mul_mem ((R₀).pow_mem (base_mem_regularAt 0) _)
    (moment_regular K _)) ?_
  apply (R₀).sum_mem
  intro a ha
  have h := S_mem_regularAt_of_pow_ne_one (0:ℂ) a
    (fun b hb ↦ by rw [zero_pow (show b ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hb).1)];norm_num)
  convert (R₀).mul_mem (scaled_residue ha i j) h using 1
  ring

def scale (K : ℕ) (z : ℂ) := z^(loss K) * (z^(QZeta3.AK K))⁻¹^K

theorem determinant_regular (K j : ℕ) :
    t^(loss K) * (t^(QZeta3.AK K))⁻¹^K * (Delta t K).coeff j ∈ R₀ := by
  let T := Polynomial.liftsRing (R₀).subtype
  let A := (X : (RatFunc ℂ)[X]) • (hankelLin t K).map C + (hankelConst t K).map C
  let B := C ((t^(QZeta3.AK K))⁻¹) • A
  let r := fun i : Fin K ↦ row K i
  have hC (x : RatFunc ℂ) (hx : x ∈ R₀) : C x ∈ T :=
    (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.C'_mem_lifts ⟨⟨x,hx⟩,rfl⟩)
  have hX : (X : (RatFunc ℂ)[X]) ∈ T :=
    (Polynomial.lifts_iff_liftsRing _ _).mp (Polynomial.X_mem_lifts (R₀).subtype)
  have hB (i l : Fin K) : C t^(r i+r l)*B i l ∈ T := by
    have hn : (t^QZeta3.AK K)⁻¹ * nrm t K = (-1)^K := by
      rw [nrm,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero),mul_one]
    have h := T.mul_mem (hC _ ((R₀).pow_mem ((R₀).neg_mem (R₀).one_mem) K))
      (T.add_mem (T.mul_mem hX (hC _ (linear_regular K i l))) (hC _ (constant_regular K i l)))
    change C t^(r i+r l) * (C ((t^QZeta3.AK K)⁻¹) *
      (X * C (nrm t K * mLin t K (i.val+l.val)) +
        C (nrm t K * mConst t K (i.val+l.val)))) ∈ T
    rw [← hn] at h
    convert h using 1
    simp only [map_mul,map_pow,r]
    ring
  have hd := QZeta3.det_weighted_mem_subring T (C t) B r r hB
  have he : (∑ i, r i)+(∑ i, r i) = loss K := by
    rw [loss, two_mul, ← Fin.sum_univ_eq_sum_range (row K)]
  rw [he,show B = C ((t^(QZeta3.AK K))⁻¹) • A from rfl,Matrix.det_smul,Fintype.card_fin,
    ← mul_assoc,← map_pow,← map_pow,← map_mul] at hd
  have hh := (coeff_mem_iff_lifts R₀ _).mpr hd j
  rw [coeff_C_mul] at hh
  exact hh

end Mersenne
