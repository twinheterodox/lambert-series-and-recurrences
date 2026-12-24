module

public import RareRepeats.LambertVariation.Assignment

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

structure Layout (a N K H Z : ℕ) where
  hub : Hub a N (K+1) H
  train : Train K (width a N (K+1) H)
  tab : Labels K H
  α : ℕ
  high : K+1 ≤ H
  few : tab.rows.card ≤ N
  hN : 0 < N
  spread : Assignment.spread tab Z
  unit : α.Coprime (wheel a N (K+1) H * train.size)
  wc : (wheel a N (K+1) H).Coprime train.size
  lc : (wheel a N (K+1) H * train.size).Coprime tab.size
  shift : ∀ i ∈ tab.rows, ∀ j : ℕ, tab.s i j ≡ α*j
      [MOD (wheel a N (K+1) H * train.size)^2]

namespace Layout

variable {a N K H Z t i j n : ℕ} (U : Layout a N K H Z)

abbrev F (_ : Layout a N K H Z) := wheel a N (K+1) H
def root := U.F * U.train.size * U.tab.size
def fits (V : Assignment U.tab Z t) := U.root.Coprime V.size

variable (V : Assignment U.tab Z t)

def W := (U.root * V.size)^2
theorem pos : 0 < U.W V := by
  have := U.train.positive
  have := U.tab.positive
  have := V.positive
  have hf : 0 < U.F := wheel_pos _ _ _ _
  unfold W root
  positivity

structure Placed (n : ℕ) : Prop where
  small : n ≡ U.α*U.hub.r [MOD U.F^2]
  early : U.train.aligned n U.α
  labels : U.tab.aligned n
  signal : V.aligned n

theorem place (hv : U.fits V) : ∃ n, U.Placed V n := by
  obtain ⟨d,hd⟩ := U.train.align U.α
  obtain ⟨l,hl⟩ := U.tab.align
  obtain ⟨v,he⟩ := V.align
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder ((U.wc.pow_left 2).pow_right 2)
    (U.α*U.hub.r) d
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder ((U.lc.pow_left 2).pow_right 2) x l
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder
    ((Nat.Coprime.pow_left 2 hv).pow_right 2) y v
  have h1 := (hz.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ U.tab.size) 2)).trans hy
  exact ⟨z,⟨((h1.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)).trans hx),
    U.train.transfer hd ((h1.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2)).trans hx'),
    U.tab.transfer hl ((hz.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2)).trans hy'),
    V.transfer he hz'⟩⟩

variable {U V}
theorem Placed.transfer {r : ℕ} (hr : U.Placed V r) (hn : n ≡ r [MOD U.W V]) :
    U.Placed V n := by
  unfold W root at hn
  have h1 := hn.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)
  have h2 := h1.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)
  exact ⟨(h2.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2)).trans hr.small,
    U.train.transfer hr.early (h2.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2)),
    U.tab.transfer hr.labels (h1.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2)),
    V.transfer hr.signal (hn.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) 2))⟩

end Layout
end LambertVariation.Congruence
