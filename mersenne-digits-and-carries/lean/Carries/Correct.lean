module
public import Carries.Sample

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

theorem residue_zero : Tendsto residue atTop (𝓝 0) := by
  have h := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change Tendsto (fun X : ℕ => (6*(X:ℝ)+4)*q X) atTop (𝓝 0)
  simpa only [mul_zero,add_zero,add_mul,mul_assoc,q]
    using (h.const_mul 6).add (q_zero.const_mul 4)

namespace Pool.Groups
open scoped Classical
variable {P C Y X : ℕ} {ε y r : ℝ} (a : Groups (C+1))

theorem block_bound (ha : a.Primes) (hp : 0 < P) (hx : 0 < X)
    (hk : (↑(C+1:ℕ):ℝ) ≤ 2^P) (hu : P ≤ 2*X) {b f : ℕ → ℝ}
    (hfirst : ∀ m, Int.fract (2^m*(y-r)+q (distNext P m)*a.w (m/P)) ≤
      b m + f (m/P) + q (distNext P m))
    (hmean : mean X (penalty P f) ≤ 3*(ε+6/P)) :
    mean X (err (y+value (a.block P)) r) ≤ mean X b + 3*ε+21/P + residue X := by
  let g := charge (truncVal (a.baseline P) (3*X))
  have ht : mean X (err (y+value (a.block P)) r) ≤
      mean X (fun m => b m + penalty P f m + g m + residue X) := by
    refine mean_mono (fun m hm => (a.read_block ha hp hk hu hm y r).trans ?_)
    unfold g penalty
    linarith [hfirst m]
  rw [mean_add,mean_add,mean_add,mean_const hx] at ht
  have hg : mean X g ≤ 3/P := a.base_cost hp X
  simp only [div_eq_mul_inv] at hg hmean ⊢
  linarith

theorem bound_initial (ha : a.Good Y ε) (hp : 0 < P) (hx : 0 < X)
    (hr : Rot (r-y) P) (hc : (C:ℝ) = (2^P-1)*Int.fract (r-y))
    (hk : (↑(C+1:ℕ):ℝ) ≤ 2^P) (hu : P ≤ 2*X) :
    mean X (err (y+value (a.block P)) r) ≤
      mean X (err y r) + 3*ε+21/P + residue X := by
  apply a.block_bound ha.prime hp hx hk hu _ (small_sample hp hx hu a.loss_nn ha.partial_mean)
  intro m
  have hl := a.loss_nn (m/P)
  have he : 0 ≤ err y r m := Int.fract_nonneg _
  have hq := q_pos (distNext P m)
  rcases a.w_case (m/P) with h|h|h
  · rw [h,mul_zero,add_zero]
    unfold err at *
    linarith
  · exact (a.first_full hr hc hp m h).trans (by linarith)
  exact (Int.fract_lt_one _).le.trans (by linarith)

theorem bound_period (ha : a.Good Y ε) (hp : 0 < P) (hx : 0 < X)
    (hr : Rot (r-y) P) (hc : (C:ℝ) = (2^P-1)*Int.fract (r-y))
    (hk : (↑(C+1:ℕ):ℝ) ≤ 2^P) (hd : span a.pool * P ∣ X) :
    mean X (err (y+value (a.block P)) r) ≤ 3*ε+21/P + residue X := by
  have hd' := dvd_trans (dvd_mul_left P (span a.pool)) hd
  have hu : P ≤ X := Nat.le_of_dvd hx hd'
  have he : X/P*P = X := Nat.div_mul_cancel hd'
  have hm := Nat.div_pos hu hp
  have hs : span a.pool ∣ X/P := by
    obtain ⟨v,hv⟩ := hd
    exact ⟨v,mul_right_cancel₀ hp.ne' (he.trans (by rw [hv]; ring))⟩
  have hmean := penalty_mean hp hx he.ge (by rw [he]; omega) a.fee_nn (ha.full _ hm hs)
  have h1 (m : ℕ) : Int.fract (2^m*(y-r)+q (distNext P m)*a.w (m/P)) ≤
      0 + a.fee (m/P) + q (distNext P m) := by
    have hf := a.fee_nn (m/P)
    have hq := q_pos (distNext P m)
    rcases a.fee_case (m/P) with h|h
    · exact (a.first_full hr hc hp m h).trans (by linarith)
    exact (Int.fract_lt_one _).le.trans (by linarith)
  simpa only [mean_const hx,zero_add] using
    a.block_bound (b := fun _ => 0) ha.prime hp hx hk (by omega) h1 hmean

end Pool.Groups

end Carries
