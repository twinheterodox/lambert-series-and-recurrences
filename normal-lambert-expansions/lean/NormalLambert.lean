module
public import LargeBases
public import NormalLambert.Continuum
public import NormalLambert.Delete

@[expose] public section
namespace NormalLambert
open Filter LargeBases

/-- The same observation set separates the records in every four-choice fiber. -/
theorem recovery (h : ℝ → ℝ) (hh : Tendsto h atTop atTop) :
    ∃ U, Sparse h U ∧ 2 ∈ U ∧
      ∀ a a', Digits 4 a → Digits 4 a' → value a 2 = value a' 2 →
        (∀ n ∈ U, a n = a' n) → a = a' := by
  obtain ⟨U,hu,ht,_,hr⟩ := universal hh
  exact ⟨U,hu,ht,hr⟩

end NormalLambert
