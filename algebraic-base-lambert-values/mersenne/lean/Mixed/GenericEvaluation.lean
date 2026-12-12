module

public import Mixed.GenericSpecialization
public import Mixed.LocalEvaluation

@[expose] public section

/- Adapted to polynomial weights for Lean 4.36.0 from uplift-universal-inc/qzeta_3-irrationality, revision d12d56f. -/

open Polynomial Finset

namespace QZeta3.Mix

-- The local weights vary with the hypothetical relation.
set_option linter.concreteInstances false

variable [Weights]

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

theorem natCast_pow_ne_one {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    (p : 𝕜)^n ≠ 1 := by
  have hpn : 1 < p^n := Nat.one_lt_pow (by omega : n ≠ 0) (by omega : 1 < p)
  intro h
  have he : p^n=1 := by exact_mod_cast h
  omega

theorem localizationData_natCast {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    LocalizationData (regularAt (p : 𝕜)) (RatFunc.X : RatFunc 𝕜) K := by
  refine ⟨base_mem_regularAt _, inv_base_mem_regularAt _ ?_, ?_⟩
  · exact_mod_cast (show p ≠ 0 by omega)
  · intro n hn
    exact inv_geometric_mem_regularAt _ n (natCast_pow_ne_one hp (mem_Icc.mp hn).1)

theorem Delta_coeff_mem_regularAt_natCast {p : ℕ} (hp : 2 ≤ p) (K i : ℕ) :
    (Delta (RatFunc.X : RatFunc 𝕜) K).coeff i ∈ regularAt (p : 𝕜) :=
  (localizationData_natCast hp K).Delta_coeff_mem i

end QZeta3.Mix
