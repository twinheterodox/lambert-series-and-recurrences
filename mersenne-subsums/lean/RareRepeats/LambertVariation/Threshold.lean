module

public import RareRepeats.LambertVariation.Product

@[expose] public section
noncomputable section
namespace LambertVariation.Regime.Source
open Finset Real Filter Sieve
open scoped Classical

variable {R : Regime} {f : ℕ → ℤ} {b : ℕ} (S : Source R f) (A : Sequence b f)

def reach (b t d v : ℕ) :=
  v.divisors.card ≤ 2^t ∧ (b:ℤ)^(4*d) ≤ contribution f (S.a*v)

def stop (b t d v : ℕ) :=
  v.divisors.card ≤ 2^(t+d) ∧ (b:ℤ)^(6*d) ≤ contribution f (S.a*v)

include A in
theorem initial (d : ℕ) : ∃ t, R.Rich (S.reach b t d) := by
  exact ⟨S.w*(b^(4*d)+1),(S.linear A (b^(4*d))).mono
    (fun _ _ h => ⟨h.1,by exact_mod_cast h.2⟩)⟩

theorem ceiling {d t : ℕ} (h : R.Rich (S.reach b t d)) :
    4*d ≤ t+A.C*S.a.divisors.card := by
  obtain ⟨v,_,hv,hf⟩ := h.exists
  have h1 : 2^(4*d) ≤ A.C * (S.a*v).divisors.card := by
    have h2 := A.count_le (S.a*v)
    have h3 : ((2:ℕ)^(4*d):ℝ) ≤ (contribution f (S.a*v):ℝ) := by
      exact_mod_cast (pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2)
        (by exact_mod_cast A.hb : (2:ℤ) ≤ b) (4*d)).trans hf
    exact_mod_cast h3.trans h2
  have h2 := h1.trans (Nat.mul_le_mul_left _
    ((count_mul _ _).trans (Nat.mul_le_mul_left _ hv)))
  rw [← mul_assoc,mul_comm _ (2^t)] at h2
  have h3 : 2^(4*d) ≤ 2^(t+A.C*S.a.divisors.card) := by
    rw [pow_add]
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h3

/- A failed upper bound would spend d more binary digits of divisor budget
but gain at least 2d-3 digits of signal. This descent must terminate. -/
include A in
theorem balance (d t : ℕ) (hd : 4 ≤ d) (h : R.Rich (S.reach b t d)) :
    ∃ e u, d ≤ e ∧ R.Rich (S.reach b u e) ∧ ¬R.Rich (S.stop b u e) := by
  by_cases hx : R.Rich (S.stop b t d)
  · let d' := 6*d/4
    have h1 : R.Rich (S.reach b (t+d) d') := by
      refine hx.mono fun v _ hv => ⟨hv.1,le_trans ?_ hv.2⟩
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by have := A.hb;omega))
        (by unfold d';omega)
    have h2 : d ≤ d' := by unfold d';omega
    obtain ⟨e,u,he,hr,hn⟩ := balance d' (t+d) (hd.trans h2) h1
    exact ⟨e,u,h2.trans he,hr,hn⟩
  · exact ⟨d,t,le_rfl,h,hx⟩
termination_by t+A.C*S.a.divisors.card-4*d
decreasing_by
  have := S.ceiling A h1
  unfold d' at *
  omega

end LambertVariation.Regime.Source
