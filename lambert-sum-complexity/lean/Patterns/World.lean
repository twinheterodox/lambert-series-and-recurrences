module
public import Patterns.Rates

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Finish
open Finset Real Grid Box
open scoped Classical
noncomputable section
variable {K H : ℕ} {P : Scale}

structure World (K H : ℕ) (P : Scale) : Prop where
  far : exp (exp ((K:ℝ)/2)) ≤ P.X
  shape : exp P.U ≤ P.Z
  upper : P.Z ≤ exp (log P.X / H)
  big : 40000000000000 ≤ P.U
  third : (H:ℝ)^32 ≤ P.U
  fourth : P.U^8 ≤ exp ((K:ℝ)/2)
  early : K+1 ≤ H
  stage : P.s ≤ K
  high : 1000 ≤ H

namespace World
variable (w : World K H P)
include w
theorem xpos : 0 < P.X := (exp_pos _).trans_le w.far
theorem upos : 0 < P.U := by linarith [w.big]
theorem span : exp ((K:ℝ)/2) ≤ log P.X := (le_log_iff_exp_le w.xpos).mpr w.far
theorem power : P.U^8 ≤ log P.X := w.fourth.trans w.span
theorem room : 1000*P.U ≤ log P.X := by
  apply le_trans _ w.power
  apply le_trans _ (pow_le_pow_right₀ (by linarith [w.big] : 1 ≤ P.U) (by decide : 2 ≤ 8))
  nlinarith [w.big]
theorem logbig : 1000 ≤ log P.X := by linarith [w.big,w.room]
theorem large : 100 ≤ P.X := by linarith [log_le_self w.xpos.le,w.logbig]
theorem height : (H:ℝ) ≤ P.U := by
  have h : (1:ℝ) ≤ H := by exact_mod_cast (by have := w.high; omega : 1 ≤ H)
  exact (le_self_pow₀ h (by decide : 32 ≠ 0)).trans w.third
theorem width : 1+3*(H:ℝ)^14 ≤ P.U := by
  have h : (1000:ℝ) ≤ H := by exact_mod_cast w.high
  have h1 : (H:ℝ)^15 ≤ P.U :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ H) (by decide : 15 ≤ 32)).trans w.third
  rw [pow_succ] at h1
  nlinarith [one_le_pow₀ (n:=14) (by linarith : (1:ℝ) ≤ H)]
theorem div2 : P.U ≤ log P.X / P.U^2 := by
  rw [le_div_iff₀ (pow_pos w.upos _),← pow_succ']
  exact (pow_le_pow_right₀ (by linarith [w.big] : 1 ≤ P.U) (by decide : 3 ≤ 8)).trans w.power
theorem div1 : P.U ≤ log P.X / P.U := by
  have h := w.upos
  exact w.div2.trans (div_le_div_of_nonneg_left (by linarith [w.logbig]) h
    (le_self_pow₀ (by linarith [w.big]) (by decide)))
theorem UZ : P.U ≤ P.Z := by
  exact le_trans (by linarith [add_one_le_exp P.U]) w.shape
theorem Z1 : 1 ≤ P.Z := by linarith [w.big,w.UZ]
theorem small : log P.X / H ≤ log P.X / 8 :=
  div_le_div_of_nonneg_left (by linarith [w.logbig]) (by norm_num) (by exact_mod_cast (by have := w.high; omega : 8 ≤ H))
theorem Zroot : P.Z ≤ √P.X := by
  apply le_sqrt_of_sq_le
  apply (pow_le_pow_left₀ (by linarith [w.Z1]) w.upper 2).trans
  rw [← exp_nat_mul, ← le_log_iff_exp_le w.xpos]
  push_cast; linarith [w.small,w.logbig]
theorem shift : 2*exp (3*(H:ℝ)^14) ≤ P.Z := by
  apply le_trans _ w.shape
  refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le) ?_
  rw [← exp_add]
  exact exp_le_exp.mpr (w.width)
theorem tiny : exp ((H:ℝ)^14) ≤ P.X^(1/P.U^2) := by
  rw [Real.rpow_def_of_pos w.xpos,← mul_div_assoc,mul_one]
  apply exp_le_exp.mpr
  linarith [w.width,w.div2,show 0 ≤ (H:ℝ)^14 by positivity]
theorem depth : 2*(K+1) ≤ Sieve.depth (log P.X) := by
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil (100 * log (log P.X)))
  have h1 := (le_log_iff_exp_le (by linarith [w.logbig] : 0 < log P.X)).mpr w.span
  have h2 : 1 ≤ log (log P.X) := by
    rw [le_log_iff_exp_le (by linarith [w.logbig] : 0 < log P.X)]
    linarith [exp_one_lt_d9,w.logbig]
  push_cast
  linarith
end World
end
end E257.Finish
namespace E257.Finish.World
open Finset Real Grid Sieve
open scoped Classical
noncomputable section
variable {K H : ℕ} {P : Scale} (w : World K H P)
include w

theorem event {z : ℝ} {B : Finset ℕ} (hb : (B.card:ℝ) ≤ 3*P.Z) (hz : P.Z^2 ≤ z) :
    P.Z * badCost B z (√(3*P.X)) (exp (-3*log P.X/4)) ≤ 60 := by
  have hp : 0 < P.Z := by linarith [w.Z1]
  have hz0 : 0 < z := (pow_pos hp 2).trans_le hz
  have hZ : P.Z ≤ z := by nlinarith [w.Z1]
  have h1 : P.Z * (16/z) ≤ 16 := by
    rw [← mul_div_assoc,div_le_iff₀ hz0]
    linarith
  have h2 : P.Z * (√(3*P.X)*exp (-3*log P.X/4)) ≤ 2 := by
    have he : √P.X = exp (log P.X/2) := by
      rw [← Real.sqrt_sq (exp_pos (log P.X/2)).le,sq,← exp_add,add_halves,exp_log w.xpos]
    apply (mul_le_mul_of_nonneg_right w.upper (by positivity)).trans
    rw [sqrt_mul (by norm_num),he,mul_assoc,mul_left_comm,← exp_add,← exp_add]
    have h : exp (log P.X/H+(log P.X/2+-3*log P.X/4)) ≤ 1 :=
      exp_le_one_iff.mpr (by linarith [w.small,w.logbig])
    exact (mul_le_of_le_one_right (sqrt_nonneg _) h).trans (sqrt_le_iff.mpr (by norm_num))
  have h3 : P.Z * P.Z * (8/z) ≤ 8 := by
    rw [← mul_div_assoc,div_le_iff₀ hz0]
    rw [sq] at hz
    linarith
  have h4 : P.Z * P.Z * exp (-3*log P.X/4) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul w.upper w.upper hp.le (exp_pos _).le) (by positivity)).trans
    rw [← exp_add,← exp_add]
    exact exp_le_one_iff.mpr (by linarith [w.small,w.logbig])
  unfold badCost
  rw [mul_add,mul_add,← mul_assoc]
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le)
    (show 0 ≤ 8/z+exp (-3*log P.X/4) by positivity)
  have h6 : P.Z * (3*P.Z) * (8/z+exp (-3*log P.X/4)) ≤ 27 := by linarith only [h3,h4]
  linarith

variable {A : Set ℕ} {R t₀ t : ℕ} {a : ℝ} (g : Grid A P K H R t₀ t a)
theorem limit_bound (hc : 3*cutSize g.M K ≤ H) : P.Z^2 ≤ g.limit := by
  have h1 : 3*(cutSize g.M K:ℝ) ≤ H := by exact_mod_cast hc
  have h2 := Draw.cut_pos g
  apply (pow_le_pow_left₀ (by linarith [w.Z1]) w.upper 2).trans
  rw [← exp_nat_mul,limit,exp_le_exp,← mul_div_assoc,
    div_le_div_iff₀ (by exact_mod_cast (by have := w.high; omega : 0 < H)) h2]
  push_cast
  nlinarith [w.logbig,mul_le_mul_of_nonneg_left h1 (by linarith [w.logbig] : 0 ≤ log P.X)]

theorem price (hb : (g.fence.card:ℝ) ≤ 3*P.Z) (hc : 3*cutSize g.M K ≤ H) (hn : 120*g.M*(K+1) ≤ H) :
    (g.M:ℝ)*(K+1)*g.cost ≤ 1/2 := by
  have h1 : 120*(g.M:ℝ)*(K+1) ≤ P.Z :=
    (by exact_mod_cast hn : 120*(g.M:ℝ)*(K+1) ≤ H).trans (w.height.trans w.UZ)
  have hl := w.limit_bound g hc
  have hp : 0 < g.limit := exp_pos _
  have h2 : 0 ≤ g.cost := by unfold Grid.cost badCost; positivity
  have he : P.Z*g.cost ≤ 60 := w.event hb hl
  linarith [mul_le_mul_of_nonneg_right h1 h2]

theorem small_mod (g : Grid A P K H R t₀ t a) :
    (g.tab.t.W:ℝ) ≤ exp (log P.X/300) := by
  refine g.tab.modsize.trans (exp_le_exp.mpr ?_)
  linarith [w.room,w.big,w.width]

end
end E257.Finish.World
namespace E257.Finish
open Finset Real Grid Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t D : ℕ} {a E : ℝ}

theorem safe (w : World K H P) (r : Rates b K R t₀ t H E P.U)
    (g : Grid A P K H R t t a) (hn : (g.M:ℝ) ≤ E)
    (hf : (g.fence.card:ℝ) ≤ 3*P.Z) : Safe g ∧ Delay g := by
  obtain ⟨hd,hb,hc,hp⟩ := r.numeric hn w.stage
  have ht := r.ready.use (log P.X) (by linarith [w.height,w.room,w.big])
  have hZ := (le_self_pow₀ w.Z1 (by decide : 2 ≠ 0)).trans (w.limit_bound g hc)
  have hk : (K:ℝ)+1 ≤ H := by exact_mod_cast w.early
  have hle : factorCost P.s g.N t t ≤ factorCost P.s g.M t t := by
    unfold factorCost
    have := g.nle
    gcongr
  refine ⟨⟨⟨w.large,w.small_mod g,w.shift.trans w.Zroot,ht.2 g.M g.mpos (r.nH hn),ht.1⟩,
    hk.trans (w.height.trans (w.UZ.trans w.Zroot)),by have := w.depth; omega,
    hZ,w.price g hf hc hp, (Nat.cast_le.mpr (le_trans (by omega) hb)).trans w.height⟩,⟨by omega,w.depth⟩⟩

end
end E257.Finish
