module
public import Carries.PeriodicCarry

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory

/-- The equivalence advertised in the abstract (Theorem 4, parts 1 and 2).
KMY supplies the rational-point second moment used in the rigidity direction. -/
theorem carry_iff_table (hk : KMY) (b : ℕ) (hb : 2 ≤ b) (T : Cut → ℤ)
    (ht : Measurable T) (hv : OfValuations T) :
    HasCarry b T ↔ FiniteTable T :=
  ⟨fun h => h.finite_table hb ht (hv.valued ht) hk,fun h => h.hasCarry hb⟩

lemma valuation_count (A : Set ℕ) : OfValuations (fun u => (F A u:ℤ)) := by
  refine ⟨Set.univ,MeasurableSet.univ,by simp,?_⟩
  intro u _ v _ he
  have hh : divisors A u = divisors A v := by ext d; simp only [divisors,Set.mem_ofPred_eq,he]
  simp only [F,hh]

end Carries
