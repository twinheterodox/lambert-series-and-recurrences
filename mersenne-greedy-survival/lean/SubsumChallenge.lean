module
public import Mathlib

@[expose] public section

noncomputable section
namespace Subsum
open Finset

/-- Terms and tails use the one-based indexing of the paper. -/
def w (i : ℕ) : ℝ := 1 / (2 ^ i - 1)
def T (n : ℕ) : ℝ := ∑' j, w (n + 1 + j)
def E := T 0

def rem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => if w (i+1) ≤ rem x i then rem x i - w (i+1) else rem x i

def Pass (x : ℝ) (n : ℕ) : Prop :=
  0 ≤ x ∧ ∀ i ≤ n, rem x i ≤ T i

open Filter Topology
open scoped Classical

def frac (q a : ℕ) := (a:ℝ)/q

def pool (q : ℕ) := (Icc 0 ⌊E*q⌋₊).filter (fun a => a.Coprime q)

def passes (q X : ℕ) := (pool q).filter (fun a => Pass (frac q a) X)

def allCount (q : ℕ) : ℝ := #(pool q)

def passCount (q X : ℕ) : ℝ := #(passes q X)

def depth (B x : ℝ) := ⌊x ^ B⌋₊

def steps (B : ℝ) (q : ℕ) := depth B (Real.logb 2 q)

def family (Q : ℕ) (ev : Bool) :=
  (Icc 1 Q).filter (fun q => ev = false ∨ Even q)

def modulus (D : ℕ) (s : Bool) : ℕ := if s then 2^D+1 else 2^D-1

def periodDen (D : ℕ) (s : Bool) := 2*modulus D s

def words (D : ℕ) := (Icc 1 D).powerset

def trace (m : ℕ) (x : ℝ) := (Icc 1 m).filter (fun i => w i ≤ rem x (i-1))

def width (D : ℕ) (α : ℝ) := ⌈(D:ℝ)^α⌉₊

def shifted (D : ℕ) (s : Bool) (a : ℕ) (j : ℤ) : ℝ :=
  (a + 2*(j:ℝ))/(2*modulus D s)

def Run (D X H r : ℕ) (A : Finset ℕ) :=
  ∃ a : ℕ, 0 < a ∧ a < 2^(D+2) ∧ Odd a ∧ a.Coprime (2^(2*D)-1) ∧
    ∀ s : Bool, ∀ j : ℤ, |j| ≤ 2^H →
      Pass (shifted D s a j) X ∧ trace r (shifted D s a j) = A

theorem aggregate_limit {B : ℝ} (hB : 1 < B) (ev : Bool) :
    Tendsto (fun Q : ℕ => (∑ q ∈ family Q ev, passCount q (steps B Q)) /
        ∑ q ∈ family Q ev, allCount q) atTop (𝓝 (1/E)) := by sorry

theorem almost_every {B : ℝ} (hB : 1 < B) :
    ∃ Z : Set ℕ,
      Tendsto (fun Q : ℕ => (#((Icc 1 Q).filter (· ∈ Z)):ℝ) / Q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ => passCount q (steps B q)/allCount q)
        (atTop ⊓ 𝓟 Zᶜ) (𝓝 (1/E)) := by sorry

theorem repeating_limit {B : ℝ} (hB : 1 < B) (s : Bool) :
    Tendsto (fun D : ℕ => passCount (periodDen D s) (depth B D)/allCount (periodDen D s))
      atTop (𝓝 (1/E)) := by sorry

theorem common_runs {B α β : ℝ} (hB : 1 < B) (hb : 0 < β) (ha : β < α) (hu : α < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ r ≤ ⌊(D:ℝ)^α⌋₊, ∀ A ∈ words r,
      Run D (depth B D) (width D β) r A := by sorry

theorem longSurvival (k : ℕ) (hk : 32 ≤ k) : Pass (1/2^k) (2^60) := by sorry

end Subsum
