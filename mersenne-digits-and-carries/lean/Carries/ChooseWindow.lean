module
public import Carries.Isolation

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

variable {c m : ℝ} {S : ℕ}

lemma choose_length (_hc : 0 < c) (hm : 0 < m) (hs : 16*((S:ℝ)+1)*m ≤ c) :
    ∃ s : ℕ, S ≤ s ∧ c/2 ≤ 8*(s:ℝ)*m ∧ 8*(s:ℝ)*m ≤ c := by
  let s := ⌊c/(8*m)⌋₊
  have ha := (le_div_iff₀ (by positivity : 0 < 8*m)).mp (Nat.floor_le
    (show 0 ≤ c/(8*m) by positivity))
  have hb := (div_lt_iff₀ (by positivity : 0 < 8*m)).mp (Nat.lt_floor_add_one (c/(8*m)))
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) S) hm.le
  refine ⟨s,?_,?_,?_⟩
  · have h : (S:ℝ) ≤ s := le_of_mul_le_mul_right (by unfold s; linarith : (S:ℝ)*m ≤ s*m) hm
    exact_mod_cast h
  · unfold s; linarith
  unfold s; linarith

lemma small_density (c : ℝ) (hc : 0 < c) (S : ℕ) :
    ∃ K : ℕ, ∀ P : ℕ, K < P → ∀ m : ℝ, m ≤ 1/P → 16*((S:ℝ)+1)*m ≤ c := by
  obtain ⟨K,hK⟩ := exists_nat_gt (16*((S:ℝ)+1)/c)
  refine ⟨K,fun P hp m hm => ?_⟩
  have ha : 0 < (P:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ ha,mul_comm c]
  exact ((div_lt_iff₀ hc).mp (hK.trans (by exact_mod_cast hp))).le

end Carries
