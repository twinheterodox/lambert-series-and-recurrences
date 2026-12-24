module

public import RareRepeats.LambertVariation.Admissible

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Sieve
open Finset Real
open scoped Classical

variable {a N K H Z t i j n r p : ℕ} {U : Layout a N K H Z} {V : Assignment U.tab Z t}

namespace Frame
open Regime
variable (J : Frame U V)

theorem finish {E : Finset ℕ} {b : ℕ} {f : ℕ → ℤ} (A : Sequence b f)
    (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hg : J.Good r E n)
    (hc : Cut K (2+2*K) H (Layout.tariff a N t)) :
    reading b f ((J.Y hi).m n+(K+1)) ≤ (A.C:ℝ)*priceTag N (Layout.balance a) K * slowPrice := by
  refine (J.Y hi).finish A (by unfold Layout.balance factor;positivity) le_rfl hc ?_
    hg.picked hg.stable (J.divides hr hi hg.picked)
  intro j hj _
  change (((r+U.tab.s i j).gcd (U.W V)).divisors.card:ℝ) ≤ _ ∨
    H < j ∧ (((r+U.tab.s i j).gcd (U.W V)).divisors.card:ℝ) ≤ _
  rcases le_or_gt j H with h|h
  · left
    exact_mod_cast Layout.center J.fits hr hi (mem_Icc.mpr ⟨hj,h⟩)
  · exact .inr ⟨h,by exact_mod_cast Layout.price J.fits hr hi hj⟩

end Frame

open Regime
variable {R : Regime} {b d x : ℕ} {f : ℕ → ℤ} {S : Source R f} {C : Supply S b d}
  {L : Layout S.a N (8*d) H Z} {B : Assignment L.tab Z C.t}

structure Setting (A : Sequence b f) (C : Supply S b d) (N H : ℕ) : Prop where
  scale : Scale A S.a (Layout.balance S.a) d N
  high : 8*d+1 ≤ H
  cap : Cut (8*d) (2+2*(8*d)) H (Layout.tariff S.a N C.t)

structure Report (A : Sequence b f) (d : ℕ) (bit : Prop) (m : ℕ) : Prop where
  small : A.pulse m (8*d) < (b:ℤ)^(8*d+1)
  detect : bit ↔ (b:ℤ)^(4*d) ≤ A.pulse m (8*d)

variable {A : Sequence b f} {E : Finset ℕ}

theorem Report.equal {m m' : ℕ} {bit bit' : Prop} (u : Report A d bit m) (v : Report A d bit' m')
    (h : ∀ j ∈ Icc 1 (8*d), contribution f (m+j) ≡ contribution f (m'+j) [ZMOD (b:ℤ)^j]) :
    bit ↔ bit' := by rw [u.detect,v.detect,A.same h u.small v.small]

theorem Frame.decode (J : Frame L B) (s : Setting A C N H)
    (hr : L.Placed B r) (hi : i ∈ L.tab.rows) (hg : J.Good r E n)
    (hE : ∀ z, R.ready x C.k E z → ¬ S.stop b C.t d z)
    (hl : R.low x ≤ J.cut) (hu : ∀ z ≤ 100000*J.τ, R.room x C.k z)
    {bit : Prop} {v : ℕ} (hs : Suitable E (R.low x) v) (hv : S.reach b C.t d v)
    (he : B.v i = if bit then v else 1) :
    Report A d bit ((J.Y hi).m n) := by
  have hh : 8*d+1 ∈ Icc 1 H := mem_Icc.mpr ⟨by omega,s.high⟩
  have hp := (J.Y hi).readout A C s.scale hE (bit:=bit) hv hg.picked
    (J.divides hr hi hg.picked) (mem_Icc.mpr ⟨by omega,s.high.trans J.high⟩) (J.smooth hr hi hh)
    hg.quiet (by rw [← he];exact Layout.signal J.fits hr hi)
    (fun h => J.permitted hr hi hg (he.trans (ite_eq_left h)) hs hl hu)
    ((J.finish A hr hi hg s.cap).trans s.scale.after)
  exact ⟨hp.1,hp.2⟩

end LambertVariation.Congruence
