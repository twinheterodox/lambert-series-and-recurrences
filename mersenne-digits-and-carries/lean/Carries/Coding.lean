module
public import Carries.Definitions
public import Carries.Separation
public import Carries.Cost

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal

def lift (v : Phase) : ℝ := AddCircle.measurableEquivIco 1 0 v

@[fun_prop] theorem lift_meas : Measurable lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem lift_mem (v : Phase) : 0 ≤ lift v ∧ lift v < 1 := by
  simpa only [zero_add,Set.mem_Ico,lift] using (AddCircle.measurableEquivIco 1 0 v).property

@[simp] theorem wrap_lift (v) : wrap (lift v) = v := AddCircle.coe_equivIco (a := 0) (p := (1:ℝ))

lemma lift_wrap (v : ℝ) : lift (wrap v) = Int.fract v := by
  rw [← wrap_fract]
  change (AddCircle.equivIco (1:ℝ) 0 (wrap (Int.fract v)) : ℝ) = Int.fract v
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1:ℝ)) (a := 0) (x := Int.fract v) (by
    rw [zero_add]; exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩))

lemma lift_double (v) :
    2*lift v = (if 1 ≤ 2*lift v then 1 else 0) + lift (v+v) := by
  have he : lift (v+v) = Int.fract (2*lift v) := by
    rw [← lift_wrap,two_mul,wrap_add,wrap_lift]
  rw [he,Int.fract]
  obtain ⟨hl,hr⟩ := lift_mem v
  split
  · rw [Int.floor_eq_iff.mpr (show (↑(1:ℤ):ℝ) ≤ 2*lift v ∧ 2*lift v < ↑(1:ℤ)+1 by
      push_cast; constructor <;> linarith)]
    push_cast; ring
  rw [Int.floor_eq_iff.mpr (show (↑(0:ℤ):ℝ) ≤ 2*lift v ∧ 2*lift v < ↑(0:ℤ)+1 by
    push_cast; constructor <;> linarith)]
  simp

def digit (A : Set Cut) (u : Cut) : ℝ := if u ∈ A then 1 else 0

theorem digit_bound (A u) : 0 ≤ digit A u ∧ digit A u ≤ 1 := by
  unfold digit; split <;> simp

theorem digit_meas {A} (ha : MeasurableSet A) : Measurable (digit A) :=
  Measurable.ite ha measurable_const measurable_const

@[simp] theorem wrap_digit (A u) : wrap (digit A u) = 0 := by
  unfold digit; split
  · simpa using wrap_nat 1
  exact wrap_zero

def first (Z : Cut → Phase) := {u | 1 ≤ 2*lift (Z u)}

lemma Factor.first_meas {Z} (hz : Factor Z) : MeasurableSet (first Z) :=
  measurableSet_le measurable_const (measurable_const.mul (lift_meas.comp hz.1))

lemma Factor.code {Z} (hz : Factor Z) :
    ∀ᵐ u ∂μ, 2*lift (Z u) = digit (first Z) u + lift (Z (u+1)) := by
  filter_upwards [hz.2] with u hu
  rw [hu]
  exact lift_double _

end Carries
