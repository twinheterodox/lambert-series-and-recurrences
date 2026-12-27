module
public import Patterns.Assemble

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open E257 Real Finish
variable {P : Scale} {K H R a t r b C Q : ℕ} {β E y : ℝ}
variable {f u : ℕ → ℤ}

theorem step (w : World K H P) (z : Rates b K R C t H E P.U)
    (tab : Box.Tables K H P.s R a β)
    (hrows : K*exp ((K:ℝ)^β) ≤ E) (hQ : (Q:ℝ) ≤ P.U)
    (hsize : (P.U+1)^(P.s+5) ≤ exp ((K:ℝ)/8))
    (ha : a ∈ Icc 1 R) (hr : 0 < r) (hs : r ≤ P.s)
    (hnum : t*r+r*(2*cost) ≤ t*t)
    (hweight : t*log y + r*(2*cost*log P.Z) ≤ log P.X/300)
    (hban : (P.banned.card:ℝ) ≤ 2*P.Z)
    (hreps : ∀ W : ℕ, 0 < W → (W:ℝ) ≤ P.Z → 2 ∣ W → Supply W P.banned P.Z)
    {F : Finset (Finset ℕ)} (hF : Family f a r P.Z P.banned y F) (hcard : F.card = t)
    (hl : Limit f R P.Z P.banned (3*P.X) r)
    (hf : ∀ m, |f m| ≤ C) (hu : Integral b f Q u) (hb : 2 ≤ b) :
    Witness (Function.support f) P := by
  have hW : (tab.t.W:ℝ) ≤ P.Z := by
    refine tab.modsize.trans (le_trans ?_ w.shift)
    apply (exp_le_exp.mpr (by linarith [show 0 ≤ (H:ℝ)^14 by positivity] :
      (H:ℝ)^14 ≤ 3*(H:ℝ)^14)).trans
    linarith [exp_pos (3*(H:ℝ)^14)]
  have h2 : 2 ∣ tab.t.W := (tab.small _ Nat.prime_two (by
    have := w.high; nlinarith)).trans tab.t.prev_dvd
  have ht2 : ((t*t:ℕ):ℝ) ≤ P.Z := by
    have hh : t*t ≤ H := by
      rw [← sq]
      exact (Nat.pow_le_pow_right (by have := z.t1; omega) (by decide : 2 ≤ 20)).trans z.second
    exact (Nat.cast_le.mpr hh).trans (w.height.trans w.UZ)
  have : NeZero tab.t.W := ⟨tab.t.modpos.ne'⟩
  obtain ⟨p⟩ := hF.balance hr hW (hreps _ tab.t.modpos hW h2) hcard
    ((Nat.cast_le.mpr hnum).trans ht2)
  let v x := ∏ q ∈ row p.T x, q
  have seed := p.seed ha hnum hweight
  let D := P.banned ∪ p.P
  have guard (x : Corner r) : (v x).primeFactors ⊆ D := by
    unfold v
    rw [(p.clean.sub (p.sorted.sub x)).factors]
    exact (p.sorted.sub x).trans subset_union_right
  let M := Fintype.card (Corner r) * Fintype.card tab.t.Idx
  have hc := corner_count tab hs
  have hn : (M:ℝ) ≤ E := by
    rw [show M = _ * _ from rfl,Nat.cast_mul]
    exact (mul_le_mul hc tab.rows (by positivity) (by positivity)).trans hrows
  have hm : M ≤ H := (Nat.cast_le.mp (hn.trans z.Et)).trans z.tH
  let x₀ : Corner r := fun _ => false
  have hn' : Fintype.card tab.t.Idx ≤ M :=
    Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨x₀⟩)
  let g : E257.Grid (Function.support f) P K H R t t β :=
    ⟨a,v x₀,tab,seed x₀,M,hn',hm,D,subset_union_left,guard x₀,w.shift,w.tiny⟩
  let d : g.Sheet (Corner r) :=
    ⟨v,seed,guard,fun x => match_rows p.sorted p.matchAll x x₀,rfl⟩
  have hD : (D.card:ℝ) ≤ 3*P.Z := by
    refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    linarith [(Nat.cast_le.mpr (p.count.trans hnum)).trans ht2]
  obtain ⟨h,hd⟩ := Finish.safe w z g hn hD
  have hk : (K:ℝ) ≤ P.U := (by linarith [z.k] : (K:ℝ) ≤ E).trans (z.Et.trans z.tU)
  have hR : (R:ℝ) ≤ P.U := (by linarith [z.r] : (R:ℝ) ≤ E).trans (z.Et.trans z.tU)
  have haz : (a:ℝ) ≤ P.Z := (Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (hR.trans w.UZ)
  exact force d x₀ (hr.trans_le hs) h hd (by linarith [w.logbig,add_one_le_exp (log P.X/300)])
    orientation_abs hf hu hb (sqrt_nonneg (t:ℝ)) (z.row_price hn)
    ((fit (by linarith [w.big]) (z.base.trans (z.Et.trans z.tU)) hQ hR z.tU
      (Nat.cast_nonneg _) (hc.trans hk) P.s).trans hsize)
    (p.read hl ha haz)

end Layer

#print axioms Patterns.Layer.step

end Patterns
