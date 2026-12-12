module

public import QZeta3.Frozen.Prop31
public import QZeta3.Frozen.Prop41

@[expose] public section

/- Adapted for Lean 4.36.0 from the arithmetic assembly of Main.lean
in uplift-universal-inc/qzeta_3-irrationality at d12d56f. -/
open Polynomial Finset Filter Topology

namespace QZeta3

variable {p : ℕ}

/-- A rational number with denominator coprime to `p` which is integral after multiplication by
`p^m` is an integer. -/
theorem den_eq_one_of_coprime {r : ℚ} (hp : 0 < p) (hcop : Nat.Coprime r.den p) {m : ℕ}
    (h : (r * (p : ℚ) ^ m).den = 1) : r.den = 1 := by
  set n : ℤ := (r * (p : ℚ) ^ m).num with hn
  have hr : r = (n : ℚ) / ((p ^ m : ℕ) : ℤ) := by
    have h1 : ((r * (p : ℚ) ^ m).num : ℚ) = r * (p : ℚ) ^ m := Rat.coe_int_num_of_den_eq_one h
    have hp0 : ((p : ℚ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
    rw [← hn] at h1
    push_cast
    rw [h1]
    field_simp
  have hdvd : (r.den : ℤ) ∣ ((p ^ m : ℕ) : ℤ) := by
    rw [hr, Rat.intCast_div_eq_divInt]
    exact Rat.den_dvd _ _
  have hdvd' : r.den ∣ p ^ m := by exact_mod_cast hdvd
  exact Nat.Coprime.eq_one_of_dvd (hcop.pow_right m) hdvd'

/-- `P_K = C_K p^{−e_K} Δ_K` (as an element of `ℚ[X]`). -/
noncomputable def PK (p K : ℕ) : ℚ[X] := Delta p K * C ((CK p K : ℚ) / (p : ℚ) ^ eK K)

theorem natDegree_PK_le (p K : ℕ) : (PK p K).natDegree ≤ K :=
  (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_Delta_le p K)

/-- `P_K ∈ ℤ[X]` (Propositions 3.1 and 4.1). -/
theorem PK_coeff_den (hp : 2 ≤ p) (K i : ℕ) : ((PK p K).coeff i).den = 1 := by
  unfold PK
  rw [Polynomial.coeff_mul_C]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hrew : (Delta p K).coeff i * ((CK p K : ℚ) / (p : ℚ) ^ eK K) =
      (CK p K : ℚ) * ((Delta p K).coeff i / (p : ℚ) ^ eK K) := by ring
  rw [hrew]
  -- denominator coprime to `p` (Proposition 3.1)
  have hcop : Nat.Coprime ((CK p K : ℚ) * ((Delta p K).coeff i / (p : ℚ) ^ eK K)).den p := by
    have hdvd := Rat.mul_den_dvd (CK p K : ℚ) ((Delta p K).coeff i / (p : ℚ) ^ eK K)
    rw [Rat.den_intCast, one_mul] at hdvd
    exact Nat.Coprime.coprime_dvd_left hdvd (content_coeff hp K i)
  -- integral after multiplication by a power of `p` (Proposition 4.1)
  obtain ⟨m, hm⟩ := denominators_clear hp K i
  have hm' : ((CK p K : ℚ) * ((Delta p K).coeff i / (p : ℚ) ^ eK K) * (p : ℚ) ^ (m + eK K)).den
      = 1 := by
    have : (CK p K : ℚ) * ((Delta p K).coeff i / (p : ℚ) ^ eK K) * (p : ℚ) ^ (m + eK K) =
        (CK p K : ℚ) * (Delta p K).coeff i * (p : ℚ) ^ m := by
      have hpe : (p : ℚ) ^ eK K ≠ 0 := pow_ne_zero _ hp0
      calc (CK p K : ℚ) * ((Delta p K).coeff i / (p : ℚ) ^ eK K) * (p : ℚ) ^ (m + eK K)
          = (CK p K : ℚ) * (Delta p K).coeff i * (p : ℚ) ^ m *
              ((p : ℚ) ^ eK K / (p : ℚ) ^ eK K) := by rw [pow_add]; ring
        _ = (CK p K : ℚ) * (Delta p K).coeff i * (p : ℚ) ^ m := by
              rw [div_self hpe, mul_one]
    rw [this]
    exact hm
  exact den_eq_one_of_coprime (show 0 < p by omega) hcop hm'

end QZeta3
