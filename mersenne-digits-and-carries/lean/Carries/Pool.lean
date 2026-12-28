module
public import Carries.Loss

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

namespace Pool.Groups
open scoped Classical
open Real
variable {K Y : ℕ} {ε : ℝ}

structure Good (a : Groups K) (Y : ℕ) (ε : ℝ) : Prop where
  prime : a.Primes
  above : Above Y a.pool
  lower : 2 ≤ mass a.pool
  full : ∀ X, 0 < X → span a.pool ∣ X → mean X a.fee ≤ ε
  partial_mean : ∀ X, 0 < X → mean X a.loss ≤ ε

theorem pool_exists (K : ℕ) (he : 0 < ε) :
    ∃ B : ℝ, ∀ Y, ∃ a : Groups K, a.Good Y ε ∧ mass a.pool ≤ B := by
  let δ := ε / (3 * (K+1:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : (K:ℝ) * (3 * δ) ≤ ε := by
    have h : 3 * (K+1:ℝ) * δ = ε := by unfold δ; field_simp
    linarith
  obtain ⟨r,h2,h3⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (gt_mem_nhds hd))).exists
  have hr : exp (-r) ≤ δ := le_of_lt h3
  refine ⟨r+1+K*(r+1), fun Y => ?_⟩
  obtain ⟨a,ha⟩ := gather Y K (show 0 < r by linarith) hd
  have hl := ha.1.2.2
  have hu := sum_le_sum (s := univ) (fun i _ => (ha.2.1 i).2.2.2)
  refine ⟨a,⟨a.all_of ha.1.1 (fun i => (ha.2.1 i).1),
    a.all_of ha.1.2.1 (fun i => (ha.2.1 i).2.1),?_,
    fun _ hx hs => (a.fee_bound ha hd hr hx hs).trans hδ,
    fun _ hx => (a.loss_bound ha hd hr hx).trans
      ((mul_le_mul_of_nonneg_left (show 2*δ ≤ 3*δ by linarith)
        (Nat.cast_nonneg K)).trans hδ)⟩,?_⟩
  · rw [a.pool_mass]
    exact (h2.trans hl.1).trans (le_add_of_nonneg_right
      (sum_nonneg fun i _ => le_trans (by linarith : 0 ≤ r) (ha.2.1 i).2.2.1))
  rw [a.pool_mass]
  exact add_le_add hl.2 (by simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hu)

theorem fourth (a : Groups K) (v : ℕ) :
    (4:ℝ)^(a.hits (v+1)).card = ∏ p ∈ a.pool, (3 * test p v + 1) := by
  rw [hits,← prod_const,prod_filter]
  exact prod_congr rfl (fun p _ => by unfold test; split <;> norm_num)

theorem fourth_mean (a : Groups K) (hp : a.Primes) {X : ℕ} (hx : 0 < X)
    (hd : span a.pool ∣ X) :
    mean X (fun v => (4:ℝ)^(a.hits (v+1)).card) ≤ exp (3 * mass a.pool) := by
  rw [funext a.fourth, factor_mean hp hx hd (fun _ => 3), mass, mul_sum, exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => add_one_le_exp _)

end Pool.Groups

end Carries
