module

public import RareRepeats.LambertVariation.Regime

@[expose] public section
noncomputable section
namespace LambertVariation.Regime
open Finset Real Filter Sieve
open scoped Classical

variable (R : Regime) {f : ℕ → ℤ} {b : ℕ} (A : Sequence b f)

theorem seed_rich (M : ℕ) (hm : 1 ≤ M)
    (hM : A.tailCost*(M:ℝ)^143 < (b:ℝ)^M) :
    R.Rich (fun v => ∃ a ∈ Icc 1 M, (v.divisors.card:ℝ) ≤ envelope M ∧ 0 < f (a*v)) := by
  intro k D
  let d := 1+(wheels M:ℝ)+40*M*D*(M:ℝ)^2
  filter_upwards [R.scale k M hm d] with i hi
  obtain ⟨t,ht,hl,hr⟩ := hi
  have h1 : 1 ≤ t := by
    unfold d at ht
    linarith [show 0 ≤ 40*(M:ℝ)*D*(M:ℝ)^2 by positivity,Nat.cast_nonneg (α:=ℝ) (wheels M)]
  have h2 : (wheels M:ℝ) ≤ exp t := by
    refine le_trans ?_ (add_one_le_exp t)
    unfold d at ht
    linarith [show 0 ≤ 40*(M:ℝ)*D*(M:ℝ)^2 by positivity]
  let U : Trial := ⟨M,t,hm,h1,h2⟩
  intro E hE
  have hc : (M:ℝ)*(E.card*(5*exp (-U.cutoff))) ≤ 1/8 := by
    have he : (E.card:ℝ) ≤ D := by exact_mod_cast hE
    have h3 : 40*M*(E.card:ℝ) ≤ U.cutoff := by
      apply (le_div_iff₀ (by change 0 < (M:ℝ)^2;positivity)).mpr
      change _ ≤ t
      calc
        _ ≤ 40*M*(D:ℝ)*(M:ℝ)^2 := by gcongr
        _ ≤ t := le_trans (by
          unfold d
          linarith [Nat.cast_nonneg (α:=ℝ) (wheels M)]) ht
    have h4 := add_one_le_exp U.cutoff
    rw [exp_neg]
    field_simp
    linarith
  obtain ⟨a,ha,v,⟨hv,hd,hp⟩,hu,hc',hf⟩ := U.discover A E hc hM
  exact ⟨v,⟨⟨hv,hd,fun p h => hl.trans_lt (hp p h)⟩,hr _ hu⟩,a,ha,hc',hf⟩

include A in
theorem abundance : ∃ a w : ℕ, 1 ≤ a ∧ 1 ≤ w ∧
    R.Rich (fun v => v.divisors.card ≤ 2^w ∧ 0 < f (a*v)) := by
  obtain ⟨M,hm,hM⟩ := ((eventually_ge_atTop 1).and (poly_small A.tailCost 143 A.hb)).exists
  obtain ⟨a,ha,hr⟩ := (R.seed_rich A M hm hM).finite
  obtain ⟨w,hw,h⟩ := ((eventually_ge_atTop 1).and
    (poly_small (envelope M) 0 (by decide : 2 ≤ 2))).exists
  norm_num at h
  exact ⟨a,w,(mem_Icc.mp ha).1,hw,hr.mono fun v _ hv => ⟨by exact_mod_cast hv.1.trans h.le,hv.2⟩⟩

end LambertVariation.Regime
