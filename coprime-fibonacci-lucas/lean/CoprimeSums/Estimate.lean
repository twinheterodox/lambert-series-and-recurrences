module

public import CoprimeSums.Sample

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve

variable (m : ℕ → ℕ) (B : ℕ → Finset ℕ)
def p (i : ℕ) : ℝ := #(B i) / (m i : ℝ)
def V (S : Finset ℕ) : ℝ := ∏ i ∈ S, (1 - p m B i)
def U (S : Finset ℕ) : ℝ := ∏ i ∈ S, (1 + 2 * p m B i)
def cost (S : Finset ℕ) : ℝ := 1 + ∑ i ∈ S, (#(B i) : ℝ)

structure Valid (S : Finset ℕ) : Prop where
  pos : ∀ i ∈ S, 0 < m i
  res : ∀ i ∈ S, ∀ r ∈ B i, r < m i
  small : ∀ i ∈ S, p m B i ≤ 1 / 2
  cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j)

variable {m B} {S T : Finset ℕ}

theorem Valid.mono (h : Valid m B S) (hs : T ⊆ S) : Valid m B T :=
  ⟨fun i hi => h.pos i (hs hi), fun i hi => h.res i (hs hi),
   fun i hi => h.small i (hs hi), fun i hi j hj => h.cop i (hs hi) j (hs hj)⟩

theorem p_nn (m : ℕ → ℕ) (B : ℕ → Finset ℕ) (i : ℕ) : 0 ≤ p m B i := by
  unfold p
  positivity

theorem cost_ge (B : ℕ → Finset ℕ) (S : Finset ℕ) : 1 ≤ cost B S := by
  unfold cost
  exact le_add_of_nonneg_right (by positivity)

theorem Valid.bounds (h : Valid m B S) : 0 < V m B S ∧ V m B S ≤ 1 ∧ 1 ≤ U m B S := by
  have hpos (i : ℕ) (hi : i ∈ S) : 0 < 1 - p m B i := by linarith [h.small i hi]
  exact ⟨prod_pos hpos, prod_le_one₀ (fun i hi => (hpos i hi).le)
    (fun i _ => sub_le_self _ (p_nn m B i)), one_le_prod₀ fun i _ =>
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (p_nn m B i))⟩

theorem base_error (h : Valid m B S) (R M a : ℕ) (hM : 0 < M) :
    |C m B S R M a - R / (M : ℝ) * V m B S| ≤ 1 + R / (M : ℝ) * U m B S := by
  obtain ⟨h0,h1,h2⟩ := h.bounds
  have hc : C m B S R M a ≤ C m B ∅ R M a := by
    unfold C
    gcongr
    intro t ht
    simp [sample] at ht ⊢
    exact ⟨ht.1,ht.2.1⟩
  have hp : (0 : ℝ) ≤ R / (M : ℝ) := by positivity
  have hn : 0 ≤ C m B S R M a := by unfold C; positivity
  have ha := (abs_le.mp (empty_error m B R M a hM)).2
  have hb := mul_le_mul_of_nonneg_left h1 hp
  have hd := mul_le_mul_of_nonneg_left h2 hp
  have he := mul_nonneg hp h0.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cost_step {i : ℕ} (hi : i ∉ S) (B : ℕ → Finset ℕ) (k : ℕ) :
    cost B S ^ (k+1) + #(B i) * cost B S ^ k ≤ cost B (insert i S) ^ (k+1) := by
  have h : cost B (insert i S) = cost B S + #(B i) := by
    simp only [cost, sum_insert hi]
    ring
  have hn : 0 ≤ cost B S := zero_le_one.trans (cost_ge B S)
  rw [h, pow_succ', ← add_mul, pow_succ']
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- A depth-limited inclusion-exclusion estimate. The depth goes down only on
a forbidden branch, where a new congruence has been imposed. -/
theorem discrepancy (h : Valid m B S) (R M a k : ℕ) (hM : 0 < M)
    (co : ∀ i ∈ S, M.Coprime (m i)) :
    |C m B S R M a - R / (M : ℝ) * V m B S| ≤
      cost B S ^ k + R / (M : ℝ) * U m B S * (1/2)^k := by
  induction S using Finset.induction_on generalizing M a k with
  | empty =>
    simp only [cost, sum_empty, add_zero, one_pow, V, prod_empty, U, mul_one]
    exact (empty_error m B R M a hM).trans (le_add_of_nonneg_right (by positivity))
  | @insert i S hi ih =>
    cases k with
    | zero => simpa only [pow_zero, mul_one] using base_error h R M a hM
    | succ k =>
      have ii := mem_insert_self i S
      have ss : S ⊆ insert i S := subset_insert i S
      have C0 := co i ii
      have keep := ih (h.mono ss) M a (k+1) hM (fun j hj => co j (ss hj))
      let A := fun r => (Nat.chineseRemainder C0 a r).val
      let e := fun r => C m B S R (M*m i) (A r) - R / ((M*m i : ℕ) : ℝ) * V m B S
      have es : |∑ r ∈ B i, e r| ≤ #(B i) *
          (cost B S ^ k + R / ((M*m i : ℕ) : ℝ) * U m B S * (1/2)^k) := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun r _ => ih (h.mono ss) (M*m i) (A r) k
          (Nat.mul_pos hM (h.pos i ii)) fun j hj =>
            (co j (ss hj)).mul_left (h.cop i ii j (ss hj) (by rintro rfl; contradiction))
      have hV : V m B (insert i S) = (1 - p m B i) * V m B S := prod_insert hi
      have hU : U m B (insert i S) = (1 + 2 * p m B i) * U m B S := prod_insert hi
      have hc : C m B (insert i S) R M a - R / (M : ℝ) * V m B (insert i S) =
          (C m B S R M a - R / (M : ℝ) * V m B S) - ∑ r ∈ B i, e r := by
        rw [split_count m B S R M a i C0 (h.res i ii), hV]
        dsimp only [e, A, p]
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_mul, ← div_div]
        ring
      rw [hc, hU]
      refine (abs_sub _ _).trans ((add_le_add keep es).trans ?_)
      rw [Nat.cast_mul, ← div_div]
      unfold p
      refine le_trans ?_ (add_le_add_left (cost_step hi B k) _)
      exact le_of_eq (by ring)

end Sieve
end CoprimeSums
