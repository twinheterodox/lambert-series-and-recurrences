module
public import Carries.Strip

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def mistake (f g : Cut → ℤ) := μ.real (disagree f g)
def moved (f : Cut → ℤ) (w : Cut) := mistake (fun u => f (u+w)) f

lemma mistake_symm (f g) : mistake f g = mistake g f := by
  have he : disagree f g = disagree g f := by ext u; exact ne_comm
  rw [mistake,mistake,he]

lemma mistake_tri (f g h) : mistake f h ≤ mistake f g + mistake g h := by
  have hs : disagree f h ⊆ disagree f g ∪ disagree g h := by
    intro u hu
    change f u ≠ g u ∨ g u ≠ h u
    exact or_iff_not_imp_left.mpr fun h => fun he => hu ((not_ne_iff.mp h).trans he)
  exact (measureReal_mono hs).trans (measureReal_union_le _ _)

lemma mistake_shift (f g : Cut → ℤ) (w : Cut) :
    mistake (fun u => f (u+w)) (fun u => g (u+w)) = mistake f g := by
  change (μ ((fun u => u+w) ⁻¹' disagree f g)).toReal = (μ (disagree f g)).toReal
  rw [measure_preimage_add_right]

lemma moved_tri (f : Cut → ℤ) (v w : Cut) : moved f (v+w) ≤ moved f v + moved f w := by
  have h := mistake_tri (fun u => f (u+w+v)) (fun u => f (u+w)) f
  rw [mistake_shift (fun u => f (u+v)) f w] at h
  simp only [add_assoc,add_comm w v] at h
  exact h

lemma moved_compare (f g : Cut → ℤ) (w : Cut) : moved f w ≤ 2*mistake g f + moved g w := by
  have h := mistake_tri (fun u => f (u+w)) (fun u => g (u+w)) f
  have h' := mistake_tri (fun u => g (u+w)) g f
  rw [mistake_shift,mistake_symm f g] at h
  unfold moved
  linarith

lemma moved_fixed {J} {g : Cut → ℤ} (hg : Cyl J g) (w : Cut) :
    moved g ((J:ℕ)*w) = 0 := by
  have he : disagree (fun u => g (u+J*w)) g = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun u hu => hu (hg (same_add_mul dvd_rfl _ _))
  rw [moved,mistake,he,measureReal_empty]

lemma moved_rep {D} {f g : Cut → ℤ} {v w : Cut} (hg : Cyl D g) (h : Same D v w) :
    moved f v ≤ 4*mistake g f + moved f w := by
  have he : moved g v = moved g w := by
    have : (fun u => g (u+v)) = (fun u => g (u+w)) :=
      funext fun u => hg (by rw [add_comm u,add_comm u]; exact h.add _)
    unfold moved; rw [this]
  have ha := moved_compare f g v
  have hb := moved_compare g f w
  rw [mistake_symm f g] at hb
  linarith

end Carries
