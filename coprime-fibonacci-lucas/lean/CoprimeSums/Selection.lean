module

public import CoprimeSums.Moments

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve

variable {H m X Y Q b Z : ℕ} {E F G : Finset ℕ}

/-- Shared scale of the progression. E and F cover the two ordinary bands,
G covers the exceptional moduli that meet the step. -/
structure Bands (H m X Y Q Z : ℕ) (E F G : Finset ℕ) : Prop where
  hm : m + 1 ≤ H
  hh : H = 2^(4*m)
  hx : 2*H ≤ X
  hy : Y = X^(2^H)
  hz : Z = cap Y H
  cop : ((E ∪ F ∪ G : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime
  first : ∀ i ∈ E, X < i ∧ i ≤ Y ∧ i.Coprime Q
  second : ∀ i ∈ F, Y < i ∧ i ≤ Z ∧ i.Coprime Q
  outside : ∀ i ∈ G, 2*H ≤ reduce Q i ∧ X < i
  count : #G ≤ H

variable (h : Bands H m X Y Q Z E F G)

def pool (H Q b Z : ℕ) (E G : Finset ℕ) :=
  sample (reduce Q) (forbidden H Q b) (E ∪ G) (Z^2) 1 0

include h

theorem Bands.order : 1 < X ∧ X ≤ Y ∧ Y ≤ Z := by
  have h1 := h.hm
  have h2 := h.hx
  exact ⟨by omega, h.hy.symm ▸ Nat.le_self_pow (by positivity) _,
    h.hz.symm ▸ cap_ge (by omega)⟩

theorem Bands.good (b : ℕ) :
    Budget (reduce Q) (forbidden H Q b) (E ∪ G) Z (5*H^2) (42*H^2) := by
  rw [h.hz]
  apply budget (by have := h.hm; omega) h.order.1 h.hx h.hy _ h.first
    (fun i hi => (h.outside i hi).1) h.count
  apply h.cop.mono
  simp only [coe_union]
  exact Set.union_subset_union_left _ (Set.subset_union_left)

theorem Bands.mean {T : Finset ℕ} (ht : T ⊆ E ∪ F) (b a : ℕ) :
    ∑ t ∈ pool H Q b Z E G, (hits T (a + Q*t) : ℝ) ≤
      (8 * (#(pool H Q b Z E G) : ℝ)) * ∑ n ∈ T, (1 : ℝ)/n := by
  obtain ⟨hx,hy,hz⟩ := h.order
  apply sum_hits (h.good b) (by omega)
  · intro n hn
    rcases mem_union.mp (ht hn) with he|hf
    · obtain ⟨ha,hs,hc⟩ := h.first n he
      exact ⟨by omega,by omega,hc⟩
    · obtain ⟨ha,hs,hc⟩ := h.second n hf
      exact ⟨by omega,hs,hc⟩
  · apply h.cop.mono
    intro n hn
    rcases mem_union.mp hn with hh|hh
    · rcases mem_union.mp hh with he|hg
      · exact mem_union_left _ (mem_union_left _ he)
      · exact mem_union_right _ hg
    exact mem_union_left _ (ht hh)

theorem Bands.choose (b : ℕ) {ι : Type} (T : Finset ι) (ht : #T ≤ 4*H)
    (a : ι → ℕ → ℕ) :
    ∃ t ∈ pool H Q b Z E G, (∑ j ∈ Icc 1 H, hits F (b+Q*t+j)) ≤ 2304*H*(m+1) ∧
      ∀ i ∈ T, ∀ j < Z, hits (E ∪ F) (a i j + Q*t) ≤ 2304*H^2*(j+1)*(j+2) := by
  obtain ⟨hx,hy,hz⟩ := h.order
  have hh := h.hm
  have hpos : 0 < Z := by omega
  have hu := (h.good b).bounds_count 1 0 (by decide) hpos (fun _ _ => Nat.coprime_one_left _)
  have hp : (pool H Q b Z E G).Nonempty := by
    apply card_pos.mp
    have hv := (h.good b).toValid.bounds.1
    have hq : 0 < (#(pool H Q b Z E G) : ℝ) := lt_of_lt_of_le (by positivity) hu.1
    exact_mod_cast hq
  have hr := reciprocal_bands (8+8*m) Y (hx.trans_le hy) F
    (h.cop.mono (fun _ hi => mem_union_left _ (mem_union_right _ hi))) (by
      intro i hi
      have he := h.second i hi
      have hk : Z ≤ Y ^ 2^(8+8*m) := by rw [h.hz,h.hh]; exact cap_bands m Y
      exact ⟨he.1,he.2.1.trans hk⟩)
  have hh' : (m:ℝ)+1 ≤ H := by exact_mod_cast hh
  push_cast at hr
  apply simultaneous hp (by omega) _ _ b T ht
  · intro u
    have he := reciprocal_bands H X hx E
      (h.cop.mono (fun _ hi => mem_union_left _ (mem_union_left _ hi)))
      (fun i hi => ⟨(h.first i hi).1, (h.first i hi).2.1.trans_eq h.hy⟩)
    have hs := sum_union_inter (s₁ := E) (s₂ := F) (f := fun i => (1:ℝ)/i)
    have hg : 0 ≤ ∑ i ∈ E ∩ F, (1:ℝ)/i := by positivity
    refine (h.mean (Subset.refl _) b u).trans ?_
    rw [mul_comm 8, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro u
    refine (h.mean (show F ⊆ E ∪ F from subset_union_right) b u).trans ?_
    rw [mul_comm 8, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Sieve
end CoprimeSums
