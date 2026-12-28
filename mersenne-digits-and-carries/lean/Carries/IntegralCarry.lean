module
public import Mathlib.MeasureTheory.Function.Floor
public import Carries.RealTail

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {A : Set ℕ} {p : ℕ}

lemma integral_wrap {t : ℝ} (ht : wrap t = 0) : (⌊t⌋:ℝ) = t := by
  have hz := lift_wrap t
  rw [ht,show lift 0 = 0 by simpa using lift_wrap 0,Int.fract] at hz
  linarith

theorem Moderate.not_integral (ha : Moderate A) (hi : A.Infinite) (hp : ∀ d ∈ A, 0 < d)
    (hk : KMY) (h : 0 < p) : ¬ (∀ᵐ u ∂μ, wrap (p*R A u) = 0) := by
  intro he
  let H := fun u => ⌊p*R A u⌋
  have hm : Measurable (fun u => (F A u:ℤ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (F_measurable A)
  apply no_table ha.finite hi hp
  apply (carry_iff_table hk 2 (by decide) _ hm (valuation_count A)).mp
  refine ⟨p,h,H,(measurable_const.mul (R_meas A)).floor,?_⟩
  filter_upwards [he,(measurePreserving_add_right μ (1:Cut)).quasiMeasurePreserving.ae he,
    ha.converges] with u hu hv ht
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
  change (⌊p*R A (u+1)⌋:ℝ) = _ * (⌊p*R A u⌋:ℝ) - _
  rw [integral_wrap hu,integral_wrap (show wrap (p*R A (u+1)) = 0 from hv),tail_step ht]
  norm_num
  ring

theorem huge_of_zero_phase (hi : A.Infinite) (hp : ∀ d ∈ A, 0 < d)
    (hk : KMY) (he : ∀ᵐ u ∂μ, HasSum (observed A u) 0) : Huge A := by
  apply huge_of_not_moderate hk
  intro ha
  apply ha.not_integral hi hp hk (show 0 < 1 by decide)
  filter_upwards [ha.converges,he] with u hu h
  let w : ℝ →+ Phase := { toFun := wrap, map_zero' := wrap_zero, map_add' := wrap_add }
  rw [Nat.cast_one,one_mul]
  exact (hu.hasSum.map w wrap_cont).unique h

/-- The concluding Liouville example. Its circle sum vanishes almost surely. -/
theorem huge_liouville (hk : KMY) :
    ∃ A : Set ℕ, (∀ d ∈ A, 0 < d) ∧ A.Infinite ∧ thin A ∧ Liouville (x A) ∧
      FiniteCount A ∧ (∀ᵐ u ∂μ, HasSum (observed A u) 0) ∧ joint (x A) (fun _ => 0) ∧ Huge A := by
  have hz : Factor (fun _ => 0) := ⟨measurable_const,Eventually.of_forall (by simp)⟩
  have he : FiniteCount ∅ := Eventually.of_forall (by simp [divisors])
  obtain ⟨A,hp,hi,_,hd,hl,hf,_,ha,hj⟩ := realize_phase _ _ hz he
  have hs := ha.mono fun _ h => h.2
  exact ⟨A,hp,hi,hd,hl,hf,hs,hj,huge_of_zero_phase hi hp hk hs⟩

end Carries
