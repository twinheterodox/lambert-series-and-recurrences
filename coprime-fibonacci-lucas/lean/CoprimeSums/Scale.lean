module

public import CoprimeSums.Residues

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve

def cap (Y H : ℕ) := Y ^ (200*H^2)

theorem cap_ge {Y H : ℕ} (hh : 1 ≤ H) : Y ≤ cap Y H := by
  exact Nat.le_self_pow (show 200*H^2 ≠ 0 by positivity) _

theorem cap_bands (m Y : ℕ) : cap Y (2^(4*m)) ≤ Y^(2^(8+8*m)) := by
  by_cases hy : Y = 0
  · simp [hy, cap]
  unfold cap
  apply Nat.pow_le_pow_right (by omega)
  rw [pow_add, ← pow_mul, show 4*m*2 = 8*m by omega]
  exact Nat.mul_le_mul_right _ (by decide : 200 ≤ 2^8)

theorem cap_bound {H Y : ℕ} (hh : 1 ≤ H) (hy : 3 ≤ Y) {c : ℝ}
    (hc : 0 ≤ c) (hp : c ≤ (Y : ℝ)^3) :
    c ^ (42*H^2) * 4 * 2^(4*(5*H^2)) ≤ cap Y H := by
  have he : 1 ≤ H^2 := Nat.one_le_pow _ _ hh
  have hY : (3:ℝ) ≤ Y := by exact_mod_cast hy
  calc
    _ ≤ ((Y:ℝ)^3)^(42*H^2) * Y^2 * (Y:ℝ)^(4*(5*H^2)) := by
      gcongr
      · nlinarith
      · linarith
    _ ≤ _ := by
      unfold cap
      rw [← pow_mul, ← pow_add, ← pow_add, Nat.cast_pow]
      exact pow_le_pow_right₀ (by linarith) (by omega)

theorem cost_bound {H Y Q b : ℕ} {S : Finset ℕ} (hy : 3 ≤ Y) (hh : H ≤ Y)
    (hs : #S ≤ Y + H) : cost (forbidden H Q b) S ≤ (Y:ℝ)^3 := by
  calc
    _ ≤ 1 + ∑ _i ∈ S, (H:ℝ) := by
      unfold cost
      exact add_le_add_right (sum_le_sum (fun i _ => by exact_mod_cast forbidden_card H Q b i)) _
    _ ≤ 1 + ((Y:ℝ)+Y)*Y := by
      rw [sum_const, nsmul_eq_mul]
      have hs' : (#S : ℝ) ≤ (Y:ℝ) + Y := by exact_mod_cast hs.trans (Nat.add_le_add_left hh _)
      gcongr
    _ ≤ _ := by
      have hY : (3:ℝ) ≤ Y := by exact_mod_cast hy
      nlinarith [mul_nonneg (show 0 ≤ (Y:ℝ)-3 by linarith) (sq_nonneg (Y:ℝ))]

theorem budget {X Y H Q b : ℕ} {E F : Finset ℕ}
    (hh : 1 ≤ H) (hx : 1 < X) (hl : 2*H ≤ X) (hy : Y = X^(2^H))
    (hc : ((E ∪ F : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime)
    (he : ∀ i ∈ E, X < i ∧ i ≤ Y ∧ i.Coprime Q)
    (hf : ∀ i ∈ F, 2*H ≤ reduce Q i) (hn : #F ≤ H) :
    Budget (reduce Q) (forbidden H Q b) (E ∪ F) (cap Y H) (5*H^2) (42*H^2) := by
  have hm (i : ℕ) (hi : i ∈ E ∪ F) : 2*H ≤ reduce Q i := by
    rcases mem_union.mp hi with hj|hj
    · rw [reduced_full (he i hj).2.2]
      exact hl.trans (he i hj).1.le
    exact hf _ hj
  have ht := valid b hh hc hm
  have hY : X^2 ≤ Y := by
    rw [hy]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by omega) _)
  have h3 : 3 ≤ Y := by nlinarith
  have hyh : H ≤ Y := by nlinarith
  have hs : #E ≤ Y := by
    have hs' : E ⊆ Icc 1 Y := fun i hi => mem_Icc.mpr
      ⟨le_trans hx.le (he i hi).1.le,(he i hi).2.1⟩
    exact (card_le_card hs').trans (by simp)
  have hcost := cost_bound (Q := Q) (b := b) h3 hyh
    ((card_union_le E F).trans (Nat.add_le_add hs hn))
  have he1 : 1 ≤ H^2 := Nat.one_le_pow _ _ hh
  refine ⟨ht, ?_, by omega, cap_bound hh h3 (zero_le_one.trans (cost_ge _ _)) hcost⟩
  have hsum := reciprocal_bands H X hx E
    (hc.mono (show (E:Set ℕ) ⊆ ↑(E ∪ F : Finset ℕ) from fun _ hi => mem_union_left _ hi))
    (fun i hi => ⟨(he i hi).1, hy ▸ (he i hi).2.1⟩)
  have hE : ∑ i ∈ E, p (reduce Q) (forbidden H Q b) i ≤ H * (4 * (H:ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [p, reduced_full (he i hi).2.2, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast forbidden_card H Q b i) (by positivity)
  have hF : ∑ i ∈ F, p (reduce Q) (forbidden H Q b) i ≤ (H:ℝ) := by
    refine (sum_le_sum (s := F) (g := fun _ => (1 : ℝ)) (fun i hi =>
      (ht.small i (mem_union_right _ hi)).trans (by norm_num))).trans ?_
    simpa using (show (#F:ℝ) ≤ H by exact_mod_cast hn)
  have ha := sum_union_inter (f := p (reduce Q) (forbidden H Q b)) (s₁ := E) (s₂ := F)
  have hb := sum_nonneg (s := E ∩ F) (fun i _ => p_nn (reduce Q) (forbidden H Q b) i)
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hh
  push_cast
  nlinarith

end Sieve
end CoprimeSums
