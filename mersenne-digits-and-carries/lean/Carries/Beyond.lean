module
public import Carries.HighLevels

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def beyond (A : Set ℕ) (d J : ℕ) :=
  {u : Cut | ∃ j : ℕ, J < j ∧ (u+j) ∈ over A (2^(d*j))}

variable {A : Set ℕ} {d J : ℕ} {C : ℝ}

lemma beyond_meas (A d J) : MeasurableSet (beyond A d J) := by
  have he : beyond A d J = ⋃ j : ℕ, ⋃ _ : J < j, (fun u : Cut => u+j) ⁻¹' over A (2^(d*j)) := by
    ext; simp [beyond]
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (over_meas _ _).preimage (measurable_id.add_const _)

lemma beyond_shift (A d J B n) :
    rightHit (height A n B d J) ⊆ (fun u : Cut => u-J) ⁻¹' beyond A d J := by
  rintro u ⟨i,hi,h⟩
  refine ⟨i+J,by omega,Set.mem_iUnion.mpr ⟨n,?_⟩⟩
  have hh := height_test (show i-1 < height A n B d J (u+i) by omega)
  rw [threshold,show i-1+(J+1) = i+J by omega] at hh
  change 2^(d*(i+J)) < number A n (u-J+↑(i+J:ℕ))
  rw [Nat.cast_add,show u-J+(i+J) = u+i by ring]
  exact hh

lemma VisitBound.beyond_mass (hv : VisitBound C) (hc : 0 < C)
    (ha : ¬ Moderate A) (hd : 0 < d) (J) :
    (1/(C+2))^2 / 2 ≤ μ.real (beyond A d J) := by
  obtain ⟨B,n,hs⟩ := high_levels ha hd J
  let h := height A n B d J
  have hp := Nat.factorial_pos n
  have hh : Val n.factorial h := height_val A n B d J
  have hu : ∀ u, h u ≤ B := fun u => (card_filter_le _ _).trans_eq (card_range B)
  have ht : 1 ≤ ∫ u, visits B h u ∂μ := by
    rw [visit_mean (hh.cyl hp) hp hu,height_mean]; linarith
  have hx := support_mass ((hh.cyl hp).visits B) hp hc ht (hv hp hh hu)
  let E := (fun u : Cut => u-J) ⁻¹' beyond A d J
  have he : MeasurableSet E := (beyond_meas _ _ _).preimage (measurable_id.sub_const _)
  have he' : μ.real E = μ.real (beyond A d J) := by
    simp only [Measure.real,E,sub_eq_add_neg,measure_preimage_add_right]
  have hb := beyond_shift A d J B n
  have hy := hx.trans ((measureReal_mono ((reflected hh B).trans (Set.union_subset_union hb
    (Set.preimage_mono hb)))).trans (measureReal_union_le _ _))
  rw [reflect_real E he,he'] at hy
  linarith

lemma unbounded_hits (hk : KMY) (ha : ¬ Moderate A) (hd : 0 < d) :
    ∀ᵐ u ∂μ, ∀ J, u ∈ beyond A d J := by
  obtain ⟨C,hc,hv⟩ := hk.visit_bound
  have hm : Antitone (beyond A d) := by
    rintro i j hij u ⟨k,hk,ha⟩
    exact ⟨k,hij.trans_lt hk,ha⟩
  have hp := ge_of_tendsto (inter_prob hm (beyond_meas _ _))
    (Eventually.of_forall (hv.beyond_mass hc ha hd))
  have ht : 0 < μ.real (⋂ j, beyond A d j) := lt_of_lt_of_le (by positivity) hp
  suffices ∀ᵐ u ∂μ, u ∈ ⋂ j, beyond A d j by simpa using this
  apply full_cut (MeasurableSet.iInter (beyond_meas _ _)) ht
  refine Eventually.of_forall fun u hu => Set.mem_iInter.mpr fun j => ?_
  obtain ⟨k,hk,h⟩ := Set.mem_iInter.mp hu (j+1)
  refine ⟨k-1,by omega,?_⟩
  rw [add_assoc,← Nat.cast_one (R := Cut),← Nat.cast_add,show 1+(k-1)=k by omega]
  exact over_antitone (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))) h

end Carries
