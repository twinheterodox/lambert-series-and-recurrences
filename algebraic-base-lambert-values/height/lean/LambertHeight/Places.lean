module

public import LambertHeight.Resultant
public import LambertHeight.Rates

@[expose] public section
noncomputable section
namespace LambertHeight
open Polynomial Finset Real LambertAlgebraic
open scoped ComplexConjugate
variable {f g : ℤ[X]} {z : ℂ} {a δ : ℝ} {h : ℤ}

def preferred (z : ℂ) : Finset ℂ := {z,conj z}

theorem preferred_card (z : ℂ) : (preferred z).card = places z := by
  by_cases hz : z.im = 0
  · simp [preferred,places,hz,Complex.conj_eq_iff_im.mpr hz]
  have h : z ≠ conj z := Ne.symm (mt Complex.conj_eq_iff_im.mp hz)
  simp [preferred,places,hz,h]

theorem preferred_subset (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hz : aeval z f = 0) :
    preferred z ⊆ conjugates f := by
  intro w hw
  simp only [preferred,mem_insert,mem_singleton] at hw
  rw [root_iff hf]
  rcases hw with rfl|rfl
  · exact hz
  · rw [conj_eval,hz,map_zero]

def bill (z : ℂ) (a δ : ℝ) (w : ℂ) :=
  a * log (max 1 ‖w‖) + δ - (if w ∈ preferred z then 11/18*log ‖z‖ else 0)

theorem local_growth (ha : gamma < a) (hd : 0 < δ) (hz : 1 < ‖z‖)
    (hh : h ≠ 0) (hy : Z z = aeval z g / h) (w : ℂ) :
    Growth (fun K ↦ aeval w (substitute g h K)) (bill z a δ w) := by
  have hs : Growth (fun K ↦ aeval z (substitute g h K)) ((a-1/2-1/9)*log ‖z‖) := by
    have he := (Growth.power (h:ℂ)).mul (sharp_small ha hz)
    simpa only [substitute_eval g hh,hy,zero_add] using he
  have hc : Growth (fun K ↦ aeval (conj z) (substitute g h K)) ((a-1/2-1/9)*log ‖z‖) := by
    obtain ⟨c,d,hc⟩ := hs
    refine ⟨c,d,fun K hK ↦ ?_⟩
    dsimp only
    rw [conj_eval,Complex.norm_conj]
    exact hc K hK
  unfold bill
  split_ifs with hw
  · simp only [preferred,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · apply hs.weaken
      rw [max_eq_right hz.le]
      linarith
    · apply hc.weaken
      rw [Complex.norm_conj,max_eq_right hz.le]
      linarith
  have he := (Growth.power (h:ℂ)).mul (point_growth ha hd w (aeval w g / h))
  simpa only [substitute_eval g hh,zero_add,sub_zero] using he

theorem leading_one (hf : Irreducible (f.map (algebraMap ℤ ℚ))) :
    1 ≤ ‖(f.leadingCoeff:ℂ)‖ := by
  rw [Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr (nonzero hf))

theorem sum_bill (hf : Irreducible (f.map (algebraMap ℤ ℚ))) (hz : aeval z f = 0)
    (a δ : ℝ) :
    a * log ‖(f.leadingCoeff:ℂ)‖ + ∑ w ∈ conjugates f, bill z a δ w =
      a * log (measure f) + (conjugates f).card * δ - 11/18 * (places z * log ‖z‖) := by
  have hp (w : ℂ) (_ : w ∈ conjugates f) : 0 < max 1 ‖w‖ := by positivity
  have ht := zero_lt_one.trans_le (leading_one hf)
  rw [measure,log_mul ht.ne' (prod_pos hp).ne',log_prod (fun w hw ↦ (hp w hw).ne')]
  simp only [bill,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  rw [filter_mem_eq_inter,inter_eq_right.mpr (preferred_subset hf hz),preferred_card]
  ring

end LambertHeight
