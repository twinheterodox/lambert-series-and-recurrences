module
public import Patterns.FinalLayer

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer.Windows
open E257 Finish Real
variable {P : Scale} {K H R t b C Q t₀ : ℕ} {E β η : ℝ} {f u : ℕ → ℤ}
variable (w : Windows K H P) (z : Rates b K R C t H E P.U)
include w z

theorem start (hη : 12 ≤ η*H) (hban : (P.banned.card:ℝ) ≤ P.Z)
    (hab : ∀ M ≥ P.Z, ∀ D : Finset ℕ, (D.card:ℝ) ≤ M^(η/3) →
      ∃ c ∈ Icc 1 R, ∃ T : Finset ℕ, M^(η/4) ≤ T.card ∧
        (∀ e ∈ T, Pool.Piece (Function.support f) D R t₀ η (log M) c e) ∧ Pool.Separated T) :
    Rich f R P.s t P.Z P.banned (Y H P.Z) 0 := by
  let M := exp ((H:ℝ)/2*log P.Z)
  have hp := w.pos
  have hh : (4:ℝ) ≤ H := by exact_mod_cast (by have := high z; omega : 4 ≤ H)
  have hl : 0 ≤ log P.Z := by linarith [z.high,w.logZ z]
  have hm : 0 < M := exp_pos _
  have hzm : P.Z ≤ M := (log_le_iff_le_exp hp).mp (by nlinarith)
  have h2 : 2 ≤ P.Z := by linarith [w.Zlarge z,z.high]
  have hR' : (R:ℝ) ≤ M := (Nat.cast_le.mpr (hR z)).trans (z.HU.trans ((w.Zlarge z).trans hzm))
  have hx : M*M = X H P.Z 0 := by unfold M X; rw [← exp_add]; congr 1; norm_num; ring
  apply begin_rich hm _ _ _ (hab M hzm)
  · rw [← log_le_iff_le_exp hp,show log M = _ from log_exp _]
    linarith [mul_le_mul_of_nonneg_right hη hl]
  · unfold Y
    rw [← hx]
    nlinarith
  · refine le_trans (b := P.Z*P.Z) (by nlinarith [w.slots_le z 0]) ?_
    rw [Real.rpow_def_of_pos hm,← log_le_iff_le_exp (mul_pos hp hp),log_mul hp.ne' hp.ne',
      show log M = _ from log_exp _]
    linarith [mul_le_mul_of_nonneg_right hη hl]

theorem launch (htab : ∀ a ∈ Icc 1 R, Nonempty (Box.Tables K H P.s R a β))
    (hrows : K*exp ((K:ℝ)^β) ≤ E) (hQ : (Q:ℝ) ≤ P.U)
    (hsize : (P.U+1)^(P.s+5) ≤ exp ((K:ℝ)/8))
    (hRpos : 0 < R) (hban : (P.banned.card:ℝ) ≤ P.Z)
    (hreps : ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2*P.Z →
      ∀ W : ℕ, 0 < W → (W:ℝ) ≤ P.Z → 2 ∣ W → Supply W B P.Z)
    (hinit : Rich f R P.s t P.Z P.banned (Y H P.Z) 0)
    (hf : ∀ m, |f m| ≤ C) (hu : Integral b f Q u) (hb : 2 ≤ b) :
    Witness (Function.support f) P := by
  by_contra hn
  obtain ⟨j,hj,hr,D,hd,hl⟩ := plateau hinit (w.top z hn)
  obtain ⟨a,ha,F,hcard,hF⟩ := extract hj hr hd (w.mono z j) hl hRpos
  have hban' : ((P.banned ∪ D).card:ℝ) ≤ 2*P.Z := by
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    push_cast
    linarith [(Nat.cast_le.mpr hd : (D.card:ℝ) ≤ _),w.slots_le z (j+1)]
  obtain ⟨hnum,hweight⟩ := w.setup (j:=j) z (show j+1 ≤ P.s from hj)
  obtain ⟨tab⟩ := htab a ha
  exact hn (w.lift z hj D (step (w.window z j D) z tab hrows hQ hsize ha (by omega) hj
    hnum hweight hban' (hreps _ hban') hF hcard hl hf hu hb))

end Layer.Windows

#print axioms Patterns.Layer.Windows.launch

end Patterns
