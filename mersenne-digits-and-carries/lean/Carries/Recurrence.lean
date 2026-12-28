module
public import Carries.Decay

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Real
variable {z u : ℕ → ℝ} {B c : ℝ}

lemma telescope_nonneg (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ᶠ i in atTop, z i ≤ u i - u (i+1)) (hz : ∀ i, 0 ≤ z i) :
    Summable z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  apply (summable_nat_add_iff N).mp
  apply summable_of_sum_range_le (fun i => hz _) (c := u N)
  intro n
  apply (sum_le_sum (s := range n) (fun i _ => hN (i+N) (by omega))).trans
  simp only [show ∀ i, i+N+1 = i+1+N by intro;omega]
  rw [sum_range_sub' (fun i => u (i+N))]
  simpa only [zero_add] using sub_le_self (u (0+N)) (hu (n+N))

lemma converges (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ᶠ i in atTop, u (i+1) ≤ u i) :
    ∃ l, Tendsto u atTop (𝓝 l) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  let f (i) := u (i+N)
  have hm : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    unfold f
    rw [show i+1+N = i+N+1 by omega]
    exact hN _ (by omega)
  have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨i,rfl⟩; exact hu _⟩
  exact ⟨_, (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hm hb)⟩

lemma recurrence (hz : ∀ i, 0 ≤ z i) (hb : 0 ≤ B) (hc : 0 < c)
    (h : ∀ᶠ i in atTop, z (i+1) ≤ z i * exp (-c*δ i) + B*q (i+1)) :
    Tendsto z atTop (𝓝 0) := by
  let A := (1+c)*B
  let u (i : ℕ) := z i + A*q i
  have hu (i) : 0 ≤ u i := add_nonneg (hz _) (mul_nonneg
    (show 0 ≤ A by unfold A; positivity) (q_pos _).le)
  have hd : ∀ᶠ i in atTop, c*δ i*z (i+1) ≤ u i-u (i+1) := by
    filter_upwards [h] with i hi
    have hδ : δ i ≤ 1 := (div_le_iff₀ (by positivity : 0 < (i:ℝ)+1)).mpr (by
      have := Nat.cast_nonneg (α := ℝ) i; linarith)
    have h2 := mul_le_mul_of_nonneg_left hi (show 0 ≤ c*δ i+1 by
      have := δ_pos i; positivity)
    have h3 : (c*δ i+1) * (z i * exp (-c*δ i)) ≤ z i := by
      refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) (mul_nonneg (hz i)
        (exp_pos _).le)).trans_eq ?_
      rw [mul_left_comm,← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hc.le)
      (mul_nonneg hb (q_pos (i+1)).le)
    have hq : q i = q (i+1)+q (i+1) := by rw [q,q,pow_succ];ring
    unfold u A
    rw [hq]
    linarith only [h2,h3,h4]
  have hn (i) := mul_nonneg (mul_nonneg hc.le (δ_pos i).le) (hz (i+1))
  have hs := telescope_nonneg hu hd hn
  obtain ⟨l,hl⟩ := converges hu (hd.mono (fun i hi => by linarith [hn i]))
  have ht := hl.sub (q_zero.const_mul A)
  simp only [u,add_sub_cancel_right,mul_zero,sub_zero] at ht
  have hl' := ge_of_tendsto ht (Eventually.of_forall hz)
  by_cases hzero : l = 0
  · exact hzero ▸ ht
  have hpos : 0 < l := lt_of_le_of_ne hl' (Ne.symm hzero)
  have hv := (tendsto_add_atTop_iff_nat 1).mpr ht
  have hw := hv.eventually (lt_mem_nhds (show l/2 < l by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  apply (harmonic ?_).elim
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun i => (δ_pos _).le) _
    (((summable_nat_add_iff N).mpr hs).mul_left (1/(c*(l/2))))
  intro i
  have he : l/2 ≤ z (i+N+1) := (hN (i+N) (by omega)).le
  simp only [one_div]
  rw [le_inv_mul_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hc.le (δ_pos (i+N)).le)]

end Carries
