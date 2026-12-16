module

public import CoprimeSums.Bands
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve

variable (m : ℕ → ℕ) (B : ℕ → Finset ℕ)

def sample (S : Finset ℕ) (R M a : ℕ) : Finset ℕ :=
  (range R).filter fun t => t ≡ a [MOD M] ∧ ∀ i ∈ S, t % m i ∉ B i

def C (S : Finset ℕ) (R M a : ℕ) : ℝ := #(sample m B S R M a)

theorem empty_error (R M a : ℕ) (hM : 0 < M) :
    |C m B ∅ R M a - R / (M : ℝ)| ≤ 1 := by
  have he := Nat.count_modEq_card_eq_ceil R hM a
  rw [Nat.count_eq_card_filter_range] at he
  let z := ((R : ℚ) - ↑(a % M)) / M
  have hc : (⌈z⌉ : ℝ) = C m B ∅ R M a := by
    dsimp [z]
    rw [← he]
    simp [C, sample]
  have hl : (z : ℝ) ≤ ↑⌈z⌉ := by exact_mod_cast Int.le_ceil z
  have hu : (⌈z⌉ : ℝ) < ↑z + 1 := by exact_mod_cast Int.ceil_lt_add_one z
  rw [hc] at hl hu
  dsimp [z] at hl hu
  push_cast at hl hu
  rw [sub_div] at hl hu
  have hm : ((a % M : ℕ) : ℝ) / M < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < M)).mpr (by exact_mod_cast Nat.mod_lt a hM)
  have h0 : (0 : ℝ) ≤ ↑(a % M) / M := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem split_count (S : Finset ℕ) (R M a i : ℕ) (h : M.Coprime (m i))
    (hB : ∀ r ∈ B i, r < m i) :
    C m B (insert i S) R M a = C m B S R M a -
      ∑ r ∈ B i, C m B S R (M * m i) (Nat.chineseRemainder h a r).val := by
  let s := sample m B S R M a
  have hp : sample m B (insert i S) R M a = s.filter (fun t => t % m i ∉ B i) := by
    ext
    simp [s, sample, and_left_comm, and_comm]
  have hr (r : ℕ) (hr : r ∈ B i) :
      sample m B S R (M * m i) (Nat.chineseRemainder h a r).val =
        s.filter (fun t => t % m i = r) := by
    have hh := (Nat.chineseRemainder h a r).property
    ext t
    simp only [s, sample, mem_filter, ← Nat.modEq_and_modEq_iff_modEq_mul h]
    simp only [Nat.ModEq, show (Nat.chineseRemainder h a r).val % M = a % M from hh.1,
      show (Nat.chineseRemainder h a r).val % m i = r % m i from hh.2, Nat.mod_eq_of_lt (hB r hr)]
    exact ⟨fun ⟨u, ⟨v,w⟩,y⟩ => ⟨⟨u,v,y⟩,w⟩, fun ⟨⟨u,v,y⟩,w⟩ => ⟨u,⟨v,w⟩,y⟩⟩
  have sum := sum_card_fiberwise_eq_card_filter s (B i) (fun t => t % m i)
  have eq := card_filter_add_card_filter_not (s := s) (fun t => t % m i ∈ B i)
  rw [← sum, add_comm, ← hp, ← sum_congr rfl (fun r h => congrArg card (hr r h))] at eq
  rw [eq_sub_iff_add_eq]
  unfold C
  exact_mod_cast eq

end Sieve
end CoprimeSums
