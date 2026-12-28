module
public import Carries.Definitions
public import Carries.CorrectCost

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal

def late (A : Set ℕ) (Y : ℕ) := {u | ∃ d ∈ divisors A u, Y < d}

variable {A : Set ℕ} {Y d : ℕ}

theorem hits_cyl (d) : Cyl d (Hits d) := by
  intro u v he
  exact propext ⟨fun ⟨hd,h⟩ => ⟨hd,(he hd).symm.trans h⟩,fun ⟨hd,h⟩ => ⟨hd,(he hd).trans h⟩⟩

theorem hits_nat (hd : 0 < d) (m : ℕ) : Hits d m ↔ d ∣ m := by
  simp [Hits,hd,ZMod.natCast_eq_zero_iff]

theorem hits_meas (d) : MeasurableSet {u | Hits d u} := by
  by_cases h : 0 < d
  · exact (hits_cyl d).measurableSet h
  simp [Hits,h]

theorem late_meas (A Y) : MeasurableSet (late A Y) := by
  have he : late A Y = ⋃ d : ℕ, {u | d ∈ A ∧ Hits d u ∧ Y < d} := by
    ext u; simp only [late,divisors,Set.mem_ofPred_eq,Set.mem_iUnion,and_assoc]
  rw [he]
  refine MeasurableSet.iUnion fun d => ?_
  by_cases h : d ∈ A <;> by_cases hy : Y < d <;> simp [h,hy]
  simpa using hits_meas d

theorem FiniteCount.small (ha : FiniteCount A) :
    Tendsto (fun n => μ.real (late A n)) atTop (𝓝 0) := by
  have hm : Antitone (late A) := by
    rintro i j hij u ⟨d,hd,h⟩
    exact ⟨d,hd,hij.trans_lt h⟩
  have hz : μ (⋂ Y, late A Y) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ha)
    intro u hu hfin
    obtain ⟨Y,hy⟩ := hfin.bddAbove
    obtain ⟨d,hd,h⟩ := Set.mem_iInter.mp hu Y
    exact (hy hd).not_gt h
  have ht := tendsto_measure_iInter_atTop (fun i => (late_meas A i).nullMeasurableSet) hm
    ⟨0,measure_ne_top μ _⟩
  rw [hz] at ht
  simpa [Measure.real,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

lemma hits_prob (hd : 0 < d) : μ.real {u | Hits d u} = 1/d := by
  let f := digit {u | Hits d u}
  have hc : Cyl d f := (hits_cyl d).digit
  have he : (fun i : ℕ => f ((i:Cut)+1)) = test d := by
    funext i
    rw [← Nat.cast_add_one]
    simp only [f,digit,Set.mem_ofPred_eq,hits_nat hd,test]
  rw [← integral_digit (hits_meas d),← integral_add_right_eq_self f (1:Cut),
    (hc.shift 1).integral hd,he,test_exact hd dvd_rfl]

end Carries
