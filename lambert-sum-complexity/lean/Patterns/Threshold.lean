module
public import Patterns.Parameters

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Scales
open E257 Box Signal Prism Real
open scoped Classical
variable {A : Set ℕ} {k K b s c D a P l M n m : ℕ} {u v w t γ ν β δ θ ε : ℝ}

theorem exceed (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    (hq : ¬ Irrational (S A b)) (ht : 0 < θ) (ht' : θ < critical) :
    ∀ᶠ k : ℕ in atTop, ∃ s : ℕ, ∀ Z ≥ top k, ¬ Cap A Z k s (limit k s θ) := by
  obtain ⟨γ,v,w,β,hg,hv,hvw,hw,hd,hβ,hm⟩ := parameters ht ht'
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hw0 := hv.trans hvw
  have hβ0 := (mul_pos hw0 hl).trans hw
  obtain ⟨u,hu⟩ := margin hv hvw (hw.trans hβ)
  obtain ⟨a,ha,htail⟩ := Signal.unbounded hb hi hq
  obtain ⟨Q,hQ,z,hz,hs⟩ := E257.integer_tails A hb hq
  filter_upwards [hu,free hβ,volume_lt ht hg hm
      ((mul_lt_mul_of_pos_right hvw hl).trans (hw.trans hβ)),
    row_budget hg hd hβ, cutoff_size hβ0 hβ (a*a+Q.natAbs),factors hw0 hw hβ,
    sample hβ0 b] with k hmargin hfree hvol hrow hcut hf hsample
  let s := ⌊γ*√(log k)⌋₊
  let r := cutoff k β + 1
  obtain ⟨D,d⟩ := hrow s (Nat.floor_le (by positivity))
  obtain ⟨c,hc⟩ := hmargin
  have hQr : Q.natAbs ≤ r := by unfold r; omega
  have hQr' : Q.natAbs ≤ b^r := hQr.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _))
  have hQ' : (Q:ℝ) ≤ (b:ℝ)^r := by
    exact_mod_cast (show Q ≤ (b:ℤ)^r by rw [← Nat.cast_pow]; omega)
  have e : Decoder A b r := ⟨Q,z,hQ,hQ',hz,hs⟩
  refine ⟨s,fun Z hZ => obstruction gt hb ha htail e (by unfold r; omega)
    (Nat.lt_succ_self (cutoff k β)) hcut.2
    (show Layout k s D c _ _ u β from ⟨d,hc,hfree s D d⟩)
    ⟨hvol _ (Nat.lt_floor_add_one _) d.stages,hf _ d.stages,hsample _ _ d⟩ hZ⟩

theorem weaken {Z : ℕ} (h : Cap A Z k s m) (hle : m ≤ n) : Cap A Z k s n :=
  fun e G hg => (h e G hg).trans (Nat.pow_le_pow_right (by decide) hle)

lemma B_pos (θ : ℝ) (k : ℕ) : 0 < B θ k := Nat.ceil_pos.mpr (exp_pos _)

theorem word_cost (s : ℕ) (hk : 2 ≤ k) (θ : ℝ) :
    Words.cost k (B θ k) ≤ limit k s θ := by
  let m := B θ k
  have h : 1 ≤ m := B_pos _ _
  have hb : Words.cost k m ≤ Words.cost k 1 * m := by
    unfold Words.cost Words.bits
    refine le_trans (b := (k+1)*m + (k*k*m + (k+1)*((k+1)*m+m)*top k)) ?_ (le_of_eq (by ring))
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h) (Nat.add_le_add
      (Nat.le_mul_of_pos_right _ h) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.add_le_add_left h _))))
  have h1 := Under.one (le_refl k)
  have h2 := Under.one (by omega : 1 ≤ k)
  have h3 := h1.add h2 hk
  have h4 := h3.mul (h1.add (Under.one hk) hk)
  have h5 := h3.mul ((h3.mul h2).add (h2.mono (by omega) (by decide)) hk)
  have h6 := h5.mul h4
  have h7 := ((h1.mul h1).mono (by omega) (show 1+1 ≤ 6+4 by decide)).add h6 hk
  have h8 : Under k 100 (Words.cost k 1) :=
    ((h3.mono (by omega) (by decide)).add h7 hk).mono (by omega) (by decide)
  exact hb.trans (Nat.mul_le_mul h8 (Nat.le_add_right _ _))

end Scales

end Patterns
