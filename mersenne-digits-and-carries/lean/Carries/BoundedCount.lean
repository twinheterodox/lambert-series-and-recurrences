module
public import Carries.Density

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

variable {A : Set ℕ} {n : ℕ} {u : Cut}

lemma number_set (A n u) :
    (↑{d ∈ portion A n | Hits d u} : Set ℕ) = divisors A u ∩ Set.Iic n := by
  ext d
  simp only [Finset.mem_coe,mem_filter,in_portion,Set.mem_inter_iff,divisors,Set.mem_ofPred_eq,
    Set.mem_Iic]
  exact ⟨fun h => ⟨⟨h.1.2,h.2⟩,h.1.1.2⟩,fun h =>
    ⟨⟨⟨h.1.2.choose,h.2⟩,h.1.1⟩,h.1.2⟩⟩

lemma number_fixed (hu : u ∉ late A n) : number A n u = F A u := by
  have hh : divisors A u ⊆ Set.Iic n := fun i hi => le_of_not_gt fun h => hu ⟨i,hi,h⟩
  rw [F,← Set.inter_eq_self_of_subset_left hh,← number_set,Set.ncard_coe_finset]
  rfl

lemma number_large {r} (h : r < F A u) : u ∈ over A r := by
  have hf : (divisors A u).Finite := by
    by_contra hn
    rw [F,Set.Infinite.ncard hn] at h
    omega
  obtain ⟨n,hn⟩ := hf.bddAbove
  exact Set.mem_iUnion.mpr ⟨n,h.trans_eq (number_fixed (show u ∉ late A n by
    rintro ⟨d,hd,h⟩; exact h.not_ge (hn hd))).symm⟩

lemma infinite_over (h : (divisors A u).Infinite) (r : ℕ) : u ∈ over A r := by
  obtain ⟨s,hs,hc⟩ := h.exists_subset_card_eq (r+1)
  have hb := s.finite_toSet.bddAbove
  obtain ⟨n,hn⟩ := hb
  have ht : s ⊆ {d ∈ portion A n | Hits d u} := by
    rw [← Finset.coe_subset,number_set]
    exact fun i hi => ⟨hs hi,hn hi⟩
  exact Set.mem_iUnion.mpr ⟨n,show r < number A n u from
    lt_of_lt_of_le (by omega : r < #s) (card_le_card ht)⟩

lemma Moderate.finite (ha : Moderate A) : FiniteCount A := by
  let E := {u | ¬(divisors A u).Finite}
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  exact ge_of_tendsto (Summable.tendsto_atTop_zero ha) (Eventually.of_forall fun i =>
    measureReal_mono (show E ⊆ over A (2^i) from fun _ h => infinite_over h _))

lemma FiniteTable.bounded {T} (ht : FiniteTable T) :
    ∃ K : ℕ, ∀ᵐ u ∂μ, T u ≤ K := by
  obtain ⟨M,_,c,he⟩ := ht
  refine ⟨∑ d ∈ M.divisors, (c d).toNat,?_⟩
  filter_upwards [he] with u hu
  rw [hu,table,Nat.cast_sum]
  exact sum_le_sum fun d _ => by split <;> omega

lemma no_table (ha : FiniteCount A) (hi : A.Infinite) (hp : ∀ d ∈ A, 0 < d) :
    ¬ FiniteTable (fun u => (F A u:ℤ)) := by
  intro ht
  obtain ⟨K,hk⟩ := ht.bounded
  obtain ⟨s,hs,hc⟩ := hi.exists_subset_card_eq (K+1)
  have hg : Positive s := fun d hd => hp d (hs hd)
  have hz : μ {u | Hits (span s) u} = 0 := by
    apply measure_mono_null _ (ae_iff.mp (ha.and hk))
    intro u hu huh
    have hf : (↑s : Set ℕ) ⊆ divisors A u :=
      fun d hd => ⟨hs hd,Hits.of_dvd hu (hg d hd) (size_span s _ hd)⟩
    have hh := Set.ncard_le_ncard hf huh.1
    rw [Set.ncard_coe_finset,hc] at hh
    have hb : (F A u:ℤ) ≤ K := huh.2
    unfold F at hb
    omega
  have h := hits_prob hg.span_pos
  rw [(measureReal_eq_zero_iff).mpr hz] at h
  have := hg.span_pos
  exact (ne_of_gt (by positivity)) h.symm

end Carries
