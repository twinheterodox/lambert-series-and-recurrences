module
public import Carries.Definitions
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace Carries

open MeasureTheory Filter Topology

theorem dense_int : DenseRange (Int.cast : ℤ → Cut) := by
  apply Subtype.dense_iff.mpr
  change closure ((⊥ : Subring Ambient) : Set Ambient) ⊆ _
  apply closure_mono
  intro u hu
  obtain ⟨n,rfl⟩ := Subring.mem_bot.mp hu
  exact ⟨n,⟨n,rfl⟩,integers.coe_intCast n⟩

@[fun_prop] lemma res_continuous (d : ℕ) (hd : 0 < d) : Continuous (res d hd) := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ n => exact (continuous_apply n).comp continuous_subtype_val

lemma compatible {d e : ℕ} (hd : 0 < d) (he : 0 < e) (h : d ∣ e) (u : Cut) :
    ZMod.castHom h (ZMod d) (res e he u) = res d hd u := by
  apply dense_int.induction_on (p := fun u => ZMod.castHom h (ZMod d) (res e he u) = res d hd u) u
  · exact isClosed_eq ((continuous_of_discreteTopology (f := ZMod.castHom h (ZMod d))).comp
      (res_continuous _ _)) (res_continuous _ _)
  intro n
  simp

end Carries
