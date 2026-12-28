module
public import Carries.Perturb

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool Real
namespace Series

variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G] {D T : ℕ} {r : ℝ}
  (a : Series r T D) (l : Law ι G) {χ : AddChar G ℂ}

theorem damp (hn : ∃ i, χ (l.e i) ≠ 1) :
    Tendsto (fun i => ‖l.full χ (a.S i)‖) atTop (𝓝 0) := by
  have hz := change_neg l.e χ hn
  obtain ⟨N,hN⟩ := decay_factor hz
  let c := -((changeSum l.e χ).re/2)
  have hc : 0 < c := neg_pos.mpr (div_neg_of_neg_of_pos hz (by norm_num : (0:ℝ)<2))
  refine recurrence (fun i => norm_nonneg _) (B := 4*Fintype.card ι) (by positivity) hc ?_
  filter_upwards [a.strict.tendsto_atTop.eventually (eventually_ge_atTop (N+l.a+l.top))] with i hi
  let b := a.data i
  have hf := b.full_cost (a.positive i) l χ
  have hg (d) (hd : d ≤ N+l.a+l.top) : Above d (a.G i) :=
    fun _ hp => (hd.trans hi).trans_lt (b.newPrime _ hp)
  rw [b.join, l.product_full (b.old_pos (a.positive i)) b.primes
    (hg _ (by omega)) (hg _ (by omega)) b.later_all, norm_mul]
  have he := (hN (a.G i) (hg _ (by omega))).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left b.low (div_neg_of_neg_of_pos hz (by norm_num : (0:ℝ)<2)).le))
  rw [show (changeSum l.e χ).re/2 = -c from (neg_neg _).symm] at he
  refine (mul_le_mul hf he (norm_nonneg _) (by have := q_pos (i+1); positivity)).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by have := q_pos (i+1); positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (δ_pos i).le)))

theorem damp_sample {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hp : ∀ᶠ X in atTop, a.P (k X) ≤ 2*X) (hn : ∃ i, χ (l.e i) ≠ 1) :
    Tendsto (fun X => avg X (l.coeff χ (a.S (k X+1)))) atTop (𝓝 0) := by
  have he : Tendsto (fun i => ‖l.full χ (a.S i)‖ + (l.a:ℝ)*(2*δ i)
      + 4*Fintype.card ι*(q (i+1)+2*δ i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((a.damp l hn).add ((δ_zero.const_mul 2).const_mul (l.a:ℝ))).add
      (((q_zero.comp (tendsto_add_atTop_nat 1)).add (δ_zero.const_mul 2)).const_mul
        (4*(Fintype.card ι:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (he.comp hk)
  filter_upwards [hp,eventually_gt_atTop 0,eventually_ge_atTop l.top] with X hl hx ht
  have hb := (a.data (k X)).partial_cost l χ hx ht
  have hd := avg_fragment (l.coeff_periodic χ (a.S (k X)))
    (Carries.period_pos l.pos (a.positive _)) hx (l.coeff_norm χ _)
  have hr : period l.a (a.S (k X))/(X:ℝ) ≤ (l.a:ℝ)*(2*δ (k X)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.relative hx hl) (by positivity))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      norm_cast
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ a.target_pos)) (by positivity)
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add hb (hd.trans (add_le_add le_rfl hr))).trans_eq (add_comm _ _))

end Series

end Carries
