module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset
open scoped Topology

def kernel (b e n : ℕ) : ℝ := (b:ℝ)^(n%e) / ((b:ℝ)^e - 1)

def term (b : ℕ) (a : ℕ → ℤ) (n e : ℕ) : ℝ := (a e : ℝ) * kernel b e n

def series (b : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℝ := ∑' e, term b a n e

def mass (a : ℕ → ℤ) (e : ℕ) : ℝ := |(a e : ℝ)| / e

def Grid (Q : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, (Q:ℝ)*x = z

def increment (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ e ∈ range (n+2), if e ∣ n+1 then a e else 0

def small (d c K : ℕ) : Finset ℕ :=
  (range d).filter fun s => 0 < c*s%d ∧ c*s%d ≤ K

def code (d : ℕ) (I : Finset ℕ) : ℕ := ∑ p ∈ I, d/p

def bad (d c K : ℕ) := small d c K ∪ small d (d-c%d) K

def Fits (e : ℕ) (C : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → p^k ∣ e → n ≡ C p [MOD p^k]

def corner (t d s : ℕ) (I : Finset ℕ) (p : ℕ) : ℕ := t + if p ∈ I then d/p*(s%p) else 0

def sign (I : Finset ℕ) : ℤ := (-1)^I.card

def remainder (b d : ℕ) (a : ℕ → ℤ) (I : Finset ℕ) (n e : ℕ) : ℝ :=
  if d ∣ e ∧ ¬ (I = ∅ ∧ e = d) then term b a n e else 0

def value (b : ℕ) (a : ℕ → ℤ) : ℝ := ∑' e, (a e : ℝ) / ((b:ℝ)^e-1)

def subseries (b : ℕ) (A : Set ℕ) : ℝ :=
  ∑' e, A.indicator (fun j => 1/((b:ℝ)^j-1)) e

def doubled (a : ℕ → ℤ) (e : ℕ) : ℤ := if e%2 = 0 then 2*a (e/2) else 0

end SparseLambert
