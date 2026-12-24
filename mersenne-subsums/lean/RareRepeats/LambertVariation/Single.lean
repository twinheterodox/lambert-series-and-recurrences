module

public import RareRepeats.LambertVariation.Predict

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {a K H b d t i j n r v : ℕ} {f : ℕ → ℤ}

def oneRow (K H : ℕ) : Labels K H where
  rows := {0}
  p _ := 1
  base _ := 0
  pos := by simp
  large := fun _ _ _ hp hd => (hp.not_dvd_one hd).elim
  pair := by simp
  near := fun _ _ _ _ _ _ _ hp hd => (hp.not_dvd_one hd).elim
  alone := by simp
  cost := by simp

theorem oneRow_spread (hh : K+1 ≤ H) : Assignment.spread (oneRow K H) H := by
  simp only [Assignment.spread,oneRow,Labels.s,mem_singleton,mul_one,zero_add,mem_Icc]
  intro i hi k hk j hj
  omega

structure Setup (a K H : ℕ) where
  hub : Hub a 1 (K+1) H
  train : Train K (width a 1 (K+1) H)
  high : K+1 ≤ H
  wc : (wheel a 1 (K+1) H).Coprime train.size

namespace Setup
variable (U : Setup a K H)

def grid : Layout a 1 K H H where
  hub := U.hub
  train := U.train
  tab := oneRow K H
  α := 1
  high := U.high
  few := by simp [oneRow]
  hN := Nat.one_pos
  spread := oneRow_spread U.high
  unit := Nat.coprime_one_left _
  wc := U.wc
  lc := by simp [Labels.size,oneRow]
  shift := by simp [Labels.s,oneRow,Nat.ModEq.refl]

theorem mem : 0 ∈ U.grid.tab.rows := mem_singleton_self _

theorem point (j : ℕ) : U.grid.tab.s 0 j = j := by simp [grid,oneRow,Labels.s]

theorem exact_gcd {V : Assignment U.grid.tab H t} (hv : U.grid.fits V)
    (hr : U.grid.Placed V r) (hj : j ∈ Icc 1 K) :
    (r+j).gcd (U.grid.W V) = U.hub.h j * U.train.m j := by
  have he := Layout.early hv hr U.mem hj
  rw [U.point] at he
  simpa [grid,oneRow,Labels.total] using he

def signal (pv : 0 < v) (lv : Far H v) (cv : v.divisors.card ≤ 2^t) :
    Assignment U.grid.tab H t where
  v _ := v
  pos _ _ := pv
  large _ _ := lv
  cost _ _ := cv
  pair := by simp [grid,oneRow]

theorem fits {pv : 0 < v} {lv : Far H v} {cv : v.divisors.card ≤ 2^t}
    (hf : (wheel a 1 (K+1) H).Coprime v) (ht : U.train.size.Coprime v) :
    U.grid.fits (U.signal pv lv cv) := by
  simpa [Layout.fits,Layout.root,Layout.F,Assignment.size,Labels.size,grid,oneRow,signal]
    using hf.mul_left ht

theorem factors {V : Assignment U.grid.tab H t} (J : Frame U.grid V)
    (hr : U.grid.Placed V r) (hj : j ∈ Icc 1 K) (hn : n ∈ (J.draw r).pool) :
    ∃ w : ℕ, 0 < w ∧ (∀ p : ℕ, Nat.Prime p → p ∣ w → J.cut < log p) ∧
      (U.hub.h j).Coprime (U.train.m j) ∧ w.Coprime (U.hub.h j * U.train.m j) ∧
      n+j = w*(U.hub.h j * U.train.m j) := by
  let Y := J.Y U.mem
  have hh : j ∈ Icc 1 H := mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
    (mem_Icc.mp hj).2.trans ((Nat.le_succ _).trans U.high)⟩
  have hg : Y.g r j = U.hub.h j * U.train.m j := by
    change (r+U.grid.tab.s 0 j).gcd (U.grid.W V) = _
    rw [U.point,U.exact_gcd J.fits hr hj]
  have hd : Y.g r j ∣ J.P.W := Nat.gcd_dvd_right _ _
  have he : n+j = Y.rest r n j * (U.hub.h j * U.train.m j) := by
    have h := Y.identity (J.divides hr U.mem hn) j
    have hy : n+J.P.s 0 j = Y.rest r n j * Y.g r j := by
      have hx : Y.g r j ∣ n+J.P.s 0 j := by
        rw [← h]
        rw [Y.quotient hn (J.divides hr U.mem hn) (u:=Y.g r j) (by
          change Y.g r j = 1 * _
          rw [one_mul])]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact (Nat.div_mul_cancel hx).symm
    rw [hg] at hy
    exact (congrArg (n+·) (U.point j).symm).trans hy
  refine ⟨_,Nat.pos_of_ne_zero fun h => ?_,fun _ hp hu => J.later hr U.mem hh hn hp hu,
    (U.wc.of_dvd_left (U.hub.divides (mem_Icc.mp hh).2)).of_dvd_right (U.train.part hj),
    (J.smooth hr U.mem hh n hn).of_dvd_right (hg ▸ hd),he⟩
  rw [h,zero_mul] at he
  have := (mem_Icc.mp hj).1
  omega

end Setup
end LambertVariation.Cube
