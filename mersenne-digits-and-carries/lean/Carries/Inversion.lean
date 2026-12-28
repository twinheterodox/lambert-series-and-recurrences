module
public import Carries.Means

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] (v : ℕ → G)

lemma freq_fourier (u : G) (X : ℕ) :
    (freq X (fun m => v m = u) : ℂ) * Fintype.card G =
      ∑ χ : AddChar G ℂ, χ (-u) * avg X (fun m => χ (v m)) := by
  simp only [freq,mean,avg,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    div_mul_eq_mul_div,mul_div_assoc',← sum_div, sum_mul,mul_sum,
    ← AddChar.map_add_eq_mul]
  rw [sum_comm (s := univ)]
  refine congrArg (· / (X:ℂ)) (sum_congr rfl fun i _ => ?_)
  rw [AddChar.sum_apply_eq_ite,neg_add_eq_zero]
  by_cases hi : v i = u
  · simp [hi]
  simp [hi,Ne.symm hi]

theorem inversion (h : ∀ χ : AddChar G ℂ, χ ≠ 0 →
    Tendsto (fun X => avg X (fun m => χ (v m))) atTop (𝓝 0)) (u : G) :
    Tendsto (fun X => freq X (fun m => v m = u)) atTop (𝓝 (1/(Fintype.card G:ℝ))) := by
  let f := fun (χ : AddChar G ℂ) X => χ (-u) * avg X (fun m => χ (v m))
  have hl (χ : AddChar G ℂ) : Tendsto (f χ) atTop (𝓝 (if χ = 0 then 1 else 0)) := by
    by_cases hc : χ = 0
    · subst χ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with X hx
      simp [f,avg_const hx]
    simpa [f,hc] using (h χ hc).const_mul (χ (-u))
  have hs := tendsto_finsetSum univ (fun χ _ => hl χ)
  have ha : Tendsto (fun X => (freq X (fun m => v m = u) : ℂ) * Fintype.card G)
      atTop (𝓝 1) := by
    simp only [freq_fourier, f, sum_ite_eq', mem_univ, ite_true] at hs ⊢
    exact hs
  have hn : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he := ha.div_const (Fintype.card G:ℂ)
  simp only [mul_div_cancel_right₀ _ hn] at he
  simpa [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div] using
    (Complex.continuous_re.tendsto _).comp he

end Carries
