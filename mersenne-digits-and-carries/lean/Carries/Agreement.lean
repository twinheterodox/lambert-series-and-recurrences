module
public import Carries.Sequence

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {S : ℕ → Finset ℕ} {P : ℕ → ℕ} {T D : ℕ} {r : ℝ} {X m i : ℕ}

theorem Tower.approx (h : Tower S P) (hp : 2*X < P i) (hm : m < X) (r : ℝ) :
    err (x (unionOf S)) r m ≤ err (value (S i)) r m + 4*q X := by
  let z := x (unionOf S) - value (S i)
  have hz : 0 ≤ z := sub_nonneg.mpr (h.lower i).le
  have hz' : z ≤ 4*q (m+X) :=
    (sub_le_iff_le_add'.mpr (h.upper i)).trans (mul_le_mul_of_nonneg_left
      (q_le (by omega)) (by norm_num))
  have he := plus_err (value (S i)) r z m
  rw [show value (S i) + z = x (unionOf S) by unfold z;ring] at he
  apply he.trans
  apply add_le_add le_rfl
  refine (fract_le (mul_nonneg (by positivity) hz)).trans
    ((mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq ?_)
  rw [mul_left_comm,q_shift]

namespace Series
variable (a : Series r T D)

theorem sample (hx : 0 < X) (hi : 0 < i) (hl : a.P i ≤ 2*X) (hu : 2*X < a.P (i+1)) :
    mean X (err (x (unionOf a.S)) r) ≤ 30*δ (i-1) + 32*δ i + 2*residue X + 4*q X := by
  have hp := periodic_error (period_rot a.rotates (a.positive i)) (a.period_pos i) hx
  have hs := (a.data i).short _ hx hl
  have h0 := (a.data (i-1)).long
  rw [Nat.sub_add_cancel hi] at h0
  have he : mean X (err (x (unionOf a.S)) r) ≤
      mean X (fun m => err (value (a.S (i+1))) r m + 4*q X) :=
    mean_mono (fun _ hm => a.tower.approx hu hm r)
  rw [mean_add,mean_const hx] at he
  linarith [a.relative hx hl]

theorem limit : Tendsto (fun X => mean X (err (x (unionOf a.S)) r)) atTop (𝓝 0) := by
  obtain ⟨k,hk,h⟩ := a.between
  have hk' : Tendsto (fun X => k X-1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hk.eventually (eventually_ge_atTop (n+1))] with X hX
    change n ≤ k X-1
    omega
  have hf := ((((δ_zero.comp hk').const_mul 30).add
    ((δ_zero.comp hk).const_mul 32)).add (residue_zero.const_mul 2)).add (q_zero.const_mul 4)
  simp only [mul_zero,add_zero,Function.comp_def] at hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
  · exact Eventually.of_forall fun X => mean_nonneg (fun m => Int.fract_nonneg _) X
  filter_upwards [h,eventually_gt_atTop 0,hk.eventually (eventually_gt_atTop 0)] with X hh hx hi
  exact a.sample hx hi hh.1 hh.2

end Series

theorem mean_shift {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m ∧ f m ≤ 1)
    (hl : Tendsto (fun X => mean X f) atTop (𝓝 0)) :
    Tendsto (fun X => mean X (fun m => f (m+1))) atTop (𝓝 0) := by
  have he := hl.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · exact fun X => mean_nonneg (fun m => (hf (m+1)).1) X
  intro X
  change mean X (fun m => f (m+1)) ≤ mean X f + 1/(X:ℝ)
  rw [mean,mean,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := sum_range_succ' f X
  rw [sum_range_succ] at h
  linarith [(hf X).2,(hf 0).1]

end Carries
