module

public import WeightedLucas.Theorem
public import WeightedLucas.Lucas

@[expose] public section
noncomputable section
namespace WeightedLucas
open Real IntermediateField
open scoped goldenRatio

/-- Corollary 2. -/
theorem all_strides (a : ℕ) (ha : 1 ≤ a) :
    weighted a ∉ ℚ⟮Real.sqrt 5⟯ := by
  have hb : 1 < φ^(2*a) := one_lt_pow₀ one_lt_goldenRatio (by omega)
  have h := binet (2*a)
  rw [even_conj] at h
  obtain ⟨hi,hc⟩ := quadratic hb h
  rw [stride]
  exact fun ht ↦ exclusion _ hi hb hc (generated a ha ht)

end WeightedLucas
