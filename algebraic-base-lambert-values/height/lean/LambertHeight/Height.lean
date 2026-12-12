module

public import LambertHeight.Places

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Real LambertAlgebraic Filter IntermediateField
variable {z : ℂ} {f : ℤ[X]}

theorem margin (hz : 1 < ‖z‖)
    (hm : log (measure f) / (places z * log ‖z‖) < 352*π^2/2889) :
    ∃ a δ : ℝ, gamma < a ∧ 0 < δ ∧
      a * log (measure f) + (conjugates f).card * δ - 11/18 * (places z * log ‖z‖) < 0 := by
  have hp : 0 < (places z:ℝ) := by unfold places;split <;> norm_num
  have hl := log_pos hz
  have hg : 0 < gamma := by unfold gamma;positivity
  have he : gamma * (352*π^2/2889) = 11/18 := by unfold gamma;field_simp;ring
  have ht := mul_lt_mul_of_pos_left ((div_lt_iff₀ (mul_pos hp hl)).mp hm) hg
  rw [← mul_assoc,he] at ht
  let A := 11/18 * (places z * log ‖z‖) - gamma * log (measure f)
  let B := |log (measure f)| + (conjugates f).card + 1
  let δ := A/B
  have hB : 0 < B := by unfold B;positivity
  have hd : 0 < δ := div_pos (sub_pos.mpr ht) hB
  have hs : δ*B = A := div_mul_cancel₀ _ hB.ne'
  refine ⟨gamma+δ,δ,by linarith,hd,?_⟩
  unfold A B at hs
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (log (measure f))) hd.le]

/-- Theorem 1.1. Any integral equation irreducible over the rationals
can witness the height bound, in particular the primitive minimal polynomial. -/
theorem exclusion (z : ℂ) (f : ℤ[X]) (hf : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hz : aeval z f = 0) (hb : 1 < ‖z‖)
    (hm : log (measure f) / (places z * log ‖z‖) < 352*π^2/2889) :
    Z z ∉ ℚ⟮z⟯ := by
  intro hy
  obtain ⟨g,h,hh,hg⟩ := representation hf hz hy
  obtain ⟨a,δ,ha,hd,hm⟩ := margin hb hm
  have he := product_growth (conjugates f)
    (fun w K ↦ aeval w (substitute g h K)) (bill z a δ)
    (fun w _ ↦ local_growth ha hd hb hh hg w)
  have ht := (leading_growth ha (leading_one hf) g).mul he
  rw [sum_bill hf hz] at ht
  obtain ⟨K,hK,hs⟩ := ((small_frequently hb).and_eventually (ht.decays hm)).exists
  have hq : aeval z (substitute g h K) ≠ 0 := by
    rw [substitute_eval _ hh,← hg]
    exact mul_ne_zero (pow_ne_zero K (by exact_mod_cast hh : (h:ℂ) ≠ 0)) hK
  exact hs.not_ge (integral_product hf hz hq (substitute_degree g hh K))

end LambertHeight
