module
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section
noncomputable section
open Filter Topology Real Finset
open scoped Classical

/- The Scale, Witness, Ω, S and growth definitions adapt C. M. Hong,
   Growing Prime-Factor Bounds with a Small Radix, Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Reorganized for the signed support and pattern statements in Lean 4.36. -/
namespace E257

def Ω (n : ℕ) := n.primeFactorsList.length

section
variable (A : Set ℕ) (b : ℕ)
def S : ℝ := ∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0
end

structure Scale where
  s : ℕ
  X : ℝ
  U : ℝ
  Z : ℝ
  banned : Finset ℕ

def freePart (P : Scale) (e : ℕ) : Prop :=
  Squarefree e ∧ ∀ p : ℕ, p.Prime → p ∣ e → P.Z < p ∧ p ∉ P.banned

def Witness (A : Set ℕ) (P : Scale) : Prop :=
  ∃ d : ℕ, d ∈ A ∧ (d:ℝ) ≤ 3 * P.X ∧ P.s < d.primeFactors.card ∧
    d.primeFactors.card ≤ d.primeFactorsList.length ∧ (d.primeFactorsList.length:ℝ) ≤ P.U ∧
    ∃ c e : ℕ, d = c*e ∧ (c:ℝ) ≤ P.X ^ (1 / P.U^2) ∧ 1 < e ∧ freePart P e

def scale (γ β : ℝ) (k : ℕ) (X : ℝ) (B : Finset ℕ) : Scale :=
  ⟨⌊γ*√(log k)⌋₊, X, exp ((k:ℝ)^β), X ^ (1 / exp ((k:ℝ)^β)), B⟩

def OnScales (γ β : ℝ) (f : ℕ → Scale → Prop) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ X : ℝ, exp (exp k) ≤ X → ∀ B : Finset ℕ,
    (∀ p ∈ B, Nat.Prime p) → (B.card:ℝ) ≤ (scale γ β k X B).Z →
    f k (scale γ β k X B)
namespace SmallRadix
variable (A : Set ℕ)
def Growing : Prop :=
  ∀ γ β : ℝ, 0 < γ → log 2 / 2 * γ^2 < β → β < 1 →
    OnScales γ β (fun _ P => Witness A P)
end SmallRadix
end E257

namespace Patterns
open E257

def PrimeProgressions : Prop :=
  ∀ n : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < n, Nat.Prime (a + d*i)

def B (θ : ℝ) (k : ℕ) := ⌈exp (θ*(log k*√(log k)))⌉₊

def critical := √(2/log 2)

variable {A : Set ℕ} {b : ℕ}
section
variable {C : Type*}
def record (col : ℕ → C) (n : ℕ) : List (C × ℕ) :=
  (n.primeFactors.sort (· ≤ ·)).map (fun q => (col q,n.factorization q))

end

namespace Rigidity
variable {ι τ : Type} [Fintype ι] [Fintype τ]

def edits (T M : Matrix ι τ ℂ) :=
  univ.filter (fun x : ι × τ => T x.1 x.2 ≠ M x.1 x.2)

def Resistant (T : Matrix ι τ ℂ) (m n : ℕ) : Prop :=
  ∀ M : Matrix ι τ ℂ, (edits T M).card ≤ m → n < M.rank

def indices (D r : ℕ) := D.divisors.filter (fun d => Ω d = r)

def divisorMatrix (A : Set ℕ) (a D E r t : ℕ) :
    Matrix (↥(indices D r)) (↥(indices E t)) ℂ :=
  Matrix.of fun d e => if a*d.val*e.val ∈ A then 1 else 0

def Example (A : Set ℕ) (Z k a r t m n : ℕ) :=
  ∃ D E : ℕ, Squarefree D ∧ Squarefree E ∧ D.Coprime E ∧
    (∀ q ∈ D.primeFactors, Z < q) ∧ (∀ q ∈ E.primeFactors, Z < q) ∧
    Ω (a*D*E) ≤ k ∧ Resistant (divisorMatrix A a D E r t) m n

end Rigidity
open Rigidity

def value (b : ℕ) (a : ℕ → ℤ) : ℝ :=
  ∑' d : ℕ, (a d : ℝ) / ((b : ℝ)^d - 1)

def flag (A : Set ℕ) (n : ℕ) : ℤ := if n ∈ A then 1 else 0

def withOne {ι : Type*} (E : ι → Set ℕ) (b : ℕ) : Option ι → ℝ
  | none => 1
  | some i => value b (flag (E i))

def layer (r : ℕ) : Set ℕ := {n | n.primeFactors.card = r+1}

variable {θ ε : ℝ}

theorem prime_patterns (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    (hq : ¬ Irrational (S A b)) (ht : 0 < θ) (ht' : θ < critical) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ a : ℕ, 1 ≤ a ∧ (a:ℝ) ≤ (k:ℝ)^((2:ℝ)+ε) ∧
      ∃ h : ℕ, h+Ω a ≤ k ∧ ∃ I : Finset (Finset (Fin h)), I.card = B θ k ∧
        (∃ i, ∀ u ∈ I, u.card = i) ∧
        ∀ Z : ℕ, ∀ J ⊆ I, ∃ p : Fin h ↪o ℕ, (∀ i, (p i).Prime ∧ Z < p i) ∧
          ∀ u ∈ I, a*(∏ i ∈ u, p i) ∈ A ↔ u ∈ J := by
  sorry

section
variable {C : Type*}
theorem ordered_colors (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    [Fintype C] (col : ℕ → C) (rule : List (C × ℕ) → Prop)
    (hr : ∀ n : ℕ, 0 < n → (n ∈ A ↔ rule (record col n))) :
    Irrational (S A b) := by
  sorry

end

theorem robust_rank (gt : PrimeProgressions) (hb : 2 ≤ b) (hi : A.Infinite)
    (hq : ¬ Irrational (S A b)) (ht : 0 < θ) (ht' : θ < critical) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ a : ℕ, 1 ≤ a ∧ (a:ℝ) ≤ (k:ℝ)^((2:ℝ)+ε) ∧
      ∃ r t : ℕ, ∀ Z, Example A Z k a r t (B θ k) (B (θ/2) k) := by
  sorry

theorem signed_growth (hb : 2 ≤ b) (f : ℕ → ℤ) (C : ℕ) (hf : ∀ n, |f n| ≤ C)
    (hi : (Function.support f).Infinite) (hrat : ∃ q : ℚ, value b f = q) :
    SmallRadix.Growing (Function.support f) := by
  sorry

theorem disjoint_independence {ι : Type*} (hb : 2 ≤ b)
    (E : ι → Set ℕ) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (hi : ∀ i, (E i).Infinite)
    (hl : ∀ i, ∃ r : ℕ, ∀ n ∈ E i, n.primeFactors.card ≤ r) :
    LinearIndependent ℚ (withOne E b) := by
  sorry

theorem layer_independence (hb : 2 ≤ b) :
    LinearIndependent ℚ (withOne layer b) := by
  sorry

end Patterns
