module
public import Patterns.Windows

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer.Windows
open E257 Finish Real
variable {P : Scale} {K H R t b C j : ℕ} {E : ℝ} {f : ℕ → ℤ}
variable (w : Windows K H P) (z : Rates b K R C t H E P.U)
include w z

theorem lift (hj : j < P.s) (D : Finset ℕ)
    (h : Witness (Function.support f) (localScale P H j D)) :
    Witness (Function.support f) P := by
  obtain ⟨d,hd,hx,hs,h1,h2,c,e,he,hc,h3,h4,h5⟩ := h
  have hl := w.below z hj
  exact ⟨d,hd,hx.trans (mul_le_mul_of_nonneg_left hl (by norm_num)),hs,h1,h2,c,e,he,
    hc.trans (rpow_le_rpow (exp_pos _).le hl (by positivity)),h3,h4,
    fun p hp hpe => ⟨(h5 p hp hpe).1,fun hmem => (h5 p hp hpe).2 (mem_union_left _ hmem)⟩⟩

theorem tiny : (R:ℝ) ≤ P.X ^ (1 / P.U^2) := by
  have h0 : 0 < P.U := by linarith [z.high]
  have hh : (R:ℝ) ≤ P.U := (Nat.cast_le.mpr (hR z)).trans z.HU
  rw [w.size, Real.rpow_def_of_pos (exp_pos _),log_exp,← mul_div_assoc,mul_one]
  have hl : P.U^2 ≤ log P.Z :=
    (pow_le_pow_right₀ (by linarith [z.high] : 1 ≤ P.U) (by decide : 2 ≤ 8)).trans
      (w.slope.trans w.big)
  apply hh.trans
  refine (le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)))
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hl h0.le

theorem top (hn : ¬Witness (Function.support f) P) :
    Limit f R P.Z P.banned (Y H P.Z P.s) P.s := by
  rintro V ⟨h,a,ha,hsize,hf⟩
  by_contra! hV
  let v := ∏ p ∈ V, p
  have hv : 0 < v := h.prod_pos
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  have hv' : 1 < v := by
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hV)
    exact (h p hp).1.one_lt.trans_le (Nat.le_of_dvd hv (dvd_prod_of_mem _ hp))
  have hm : V ⊆ (a*v).primeFactors := by
    rw [← h.factors]
    exact Nat.primeFactors_mono (dvd_mul_left _ _) (Nat.mul_pos ha0 hv).ne'
  apply hn
  refine ⟨a*v,hf,hsize.trans (mul_le_mul_of_nonneg_left (w.below z le_rfl) (by norm_num)),
    hV.trans_le (card_le_card hm),List.toFinset_card_le _,?_,a,v,rfl,
    (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (w.tiny z),hv',h.sqfree,h.free⟩
  have hlog : 0 < log P.Z := by linarith [w.logZ z,z.high]
  have hvb : (v:ℝ) ≤ 3 * exp ((H:ℝ)^(P.s+1) * log P.Z) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left v ha0)).trans hsize
  have hmass : (V.card:ℝ) ≤ (H:ℝ)^(P.s+1)+1 := by
    have h1 := length w.pos h
    rw [h.mass] at h1
    have h2 := h1.trans (log_le_log (by exact_mod_cast hv : (0:ℝ)<v) hvb)
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h2
    apply le_of_mul_le_mul_right _ hlog
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 3),w.logZ z,z.high]
  have he : V.card = Ω v := h.factors ▸
    List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hv.ne').mp h.sqfree)
  have hΩ : (Ω a:ℝ) ≤ H := Nat.cast_le.mpr ((Nat.lt_two_pow_self.le.trans
    (pow_Ω ha0)).trans ((mem_Icc.mp ha).2.trans (hR z)))
  change (Ω (a*v):ℝ) ≤ P.U
  rw [Ω_mul ha0 hv,Nat.cast_add,← he]
  linarith [powers z P.s,w.room,z.high]

end Layer.Windows

end Patterns
