module
public import Carries.Uniform

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

/-- Theorem 1, including the start residue and all distinct nonnegative shifts.
The prescription is given on the positive integers through D. -/
theorem prescribed_digits (r : ℚ) (D : ℕ) (B : Set ℕ) :
    ∃ A : Set ℕ, (∀ d ∈ A, 0 < d) ∧ A.Infinite ∧
      (∀ d, 0 < d → d ≤ D → (d ∈ A ↔ d ∈ B)) ∧ Liouville (x A) ∧ Rich A ∧
      Tendsto (fun X => mean X (fun m => err (x A) r (m+1))) atTop (𝓝 0) ∧
      Matches (x A) r ∧ Uniform A ∧ Words A := by
  let s := {d ∈ Icc 1 D | d ∈ B}
  have hs : Positive s := fun _ hd => (mem_Icc.mp (mem_filter.mp hd).1).1
  obtain ⟨y,⟨T,ht,hr⟩,hy⟩ := target r
  obtain ⟨a,ha⟩ := series_exists ht hr D hs
  have he := transfer hy a.limit
  have hu : Uniform (unionOf a.S) := fun _ _ _ _ _ _ hn u => a.joint hn u
  refine ⟨unionOf a.S,fun _ => a.positive_union,a.tower.infinite,?_,a.tower.liouville,
    a.rich,mean_shift (fun m => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) he,
    digit_agreement r _ he,hu,hu.words⟩
  intro d hd hb
  rw [a.initial hb,ha]
  simp [s,show 1 ≤ d from hd,hb]

end Carries
