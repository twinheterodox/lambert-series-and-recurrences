module
public import Carries.Means

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Real
open scoped Classical
variable {ι : Type} [Fintype ι] {G : Type} [AddCommGroup G] [Fintype G]
  {z : ℂ} {p : ℕ}

def changeSum (e : ι → G) (χ : AddChar G ℂ) := ∑ i, (χ (e i) - 1)

theorem change_neg (e : ι → G) (χ : AddChar G ℂ) (h : ∃ i, χ (e i) ≠ 1) :
    (changeSum e χ).re < 0 := by
  obtain ⟨i,hi⟩ := h
  rw [changeSum,Complex.re_sum]
  apply sum_neg'
  · intro j _
    rw [Complex.sub_re,Complex.one_re]
    exact sub_nonpos.mpr ((Complex.re_le_norm _).trans_eq (χ.norm_apply _))
  refine ⟨i,mem_univ _,?_⟩
  rw [Complex.sub_re,Complex.one_re]
  have hh := Complex.sq_norm_sub_sq_re (χ (e i))
  rw [χ.norm_apply] at hh
  have hl := (Complex.re_le_norm (χ (e i))).trans_eq (χ.norm_apply _)
  by_contra! he
  have hr : (χ (e i)).re = 1 := by linarith
  apply hi
  apply Complex.ext
  · exact hr
  rw [Complex.one_im]
  rw [hr] at hh
  nlinarith

theorem one_step (hp : 0 < p) (h : z.re^2 + z.im^2 ≤ -z.re*p) :
    ‖1 + z/(p:ℂ)‖ ≤ exp ((z.re/2)*(1/(p:ℝ))) := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hn : ‖1 + z/(p:ℂ)‖^2 ≤ 1 + z.re/(p:ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,← Complex.ofReal_natCast, Complex.div_ofReal_re,
      Complex.div_ofReal_im]
    field_simp
    nlinarith
  apply le_of_sq_le_sq _ (exp_pos _).le
  apply hn.trans
  rw [← exp_nat_mul,show ((2:ℕ):ℝ)*(z.re/2 * (1/p)) = z.re/p by push_cast;ring,add_comm]
  exact add_one_le_exp _

theorem decay_threshold (hz : z.re < 0) :
    ∃ N : ℕ, ∀ p : ℕ, N < p → ‖1 + z/(p:ℂ)‖ ≤ exp ((z.re/2)*(1/(p:ℝ))) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((z.re^2+z.im^2)/(-z.re))
  refine ⟨N,fun p hp => one_step ((Nat.zero_le _).trans_lt hp) ?_⟩
  rw [mul_comm]
  exact ((div_lt_iff₀ (by linarith)).mp (hN.trans (Nat.cast_lt.mpr hp))).le

theorem decay_factor (hz : z.re < 0) :
    ∃ N, ∀ g, Pool.Above N g →
      ‖∏ p ∈ g, (1 + z/(p:ℂ))‖ ≤ exp ((z.re/2)*Pool.mass g) := by
  obtain ⟨N,hN⟩ := decay_threshold hz
  refine ⟨N,fun g hg => ?_⟩
  rw [norm_prod, Pool.mass,mul_sum,exp_sum]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => hN _ (hg _ hp))

end Carries
