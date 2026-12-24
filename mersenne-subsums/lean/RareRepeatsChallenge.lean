module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

@[expose] public section
noncomputable section
namespace RareRepeats
open Real Filter Topology

/-- The series starts at one. The formal term at zero vanishes. -/
def w (n : ℕ) : ℝ := 1 / (2^n - 1)

def digit (A : ℕ → Bool) (n : ℕ) : ℝ := if A n then w n else 0

def subsum (A : ℕ → Bool) : ℝ := ∑' n, digit A n

/-- A selects first copies and B selects second copies. The common cutoff is H.
The spacing of consecutive repeats is equivalently a bound for all later repeats. -/
def Covers (E : ℕ → Bool) (η : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℕ, ∀ m k : ℕ, 0 < (m : ℝ) / 2^k → (m : ℝ) / 2^k < ε →
    ∃ A B : ℕ → Bool, (m : ℝ) / 2^k = subsum A + subsum B ∧
      (∀ i, B i = true → A i = true) ∧
      ∀ i, H ≤ i → B i = true → E i = true ∧
        ∀ j, i < j → B j = true → (i : ℝ) ^ (1 + η) < (j : ℝ)

def count (E : ℕ → Bool) (n m : ℕ) : ℕ :=
  ((Finset.Ioc n m).filter (fun i => E i = true)).card

/-- A closed subinterval of length s²/8192 stays that far from an arbitrary
translate of the complete set of ordinary Mersenne subsums. -/
theorem hole (a s u : ℝ) (hs : 0 < s) (hu : s ≤ 1) :
    ∃ b : ℝ, a ≤ b ∧ b + s^2/8192 ≤ a + s ∧
      ∀ x ∈ Set.Icc b (b+s^2/8192), ∀ A : ℕ → Bool, s^2/8192 ≤ |x - (u + subsum A)| := by
  sorry

/-- The local lower bound with arbitrarily small extra loss beyond one. -/
theorem local_bound (η : ℝ) (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, η * logb 2 n - 1 - δ ≤ (count E n (2*n) : ℝ) := by
  sorry

/-- The common list needs a quadratic number of opportunities in log base two.
The coefficient of the linear error depends only on the spacing exponent. -/
theorem total_bound (η : ℝ) (hp : 0 < η) (E : ℕ → Bool) (hc : Covers E η) :
    ∀ᶠ X : ℝ in atTop,
      η / 2 * (logb 2 X)^2 - (3+3*η/2) * logb 2 X ≤ (count E 0 ⌊X⌋₊ : ℝ) := by
  sorry

open Finset
open scoped Classical

def primesTo (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter Nat.Prime

def theta (x : ℝ) := ∑ p ∈ primesTo x, log p

def PrimeEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, |theta x - x| * (log x)^2 ≤ ε * x

def W := ∑' i, w i

def q (n : ℕ) : ℝ := (1/2:ℝ)^n
def R (n : ℕ) : ℝ := ∑' i, w (i+(n+1))
def partialSum (A : ℕ → Bool) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), digit A i

def Clears (n : ℕ) (x : ℝ) := ∃ z : ℤ, (n:ℝ)*x = z

def Rational (x : ℝ) := ∃ n : ℕ, 0 < n ∧ Clears n x

def OddDen (x : ℝ) := ∃ n : ℕ, Odd n ∧ Clears n x

def Rare (b : ℕ → Bool) :=
  ∃ C : ℕ, ∀ X, count b 0 X ≤ C * (Nat.log 2 (Nat.log 2 X)+1)

def oneAt (x : ℝ) (i : ℕ) : Bool := decide (Odd ⌊((2:ℕ):ℝ)^i * x⌋)

def SparseDigits (L : ℕ → Prop) (x : ℝ) :=
  Rare (oneAt x) ∧ ∃ h, ∀ i, h < i → oneAt x i = true → L i

def Thin (a : ℕ → Bool) := Summable (fun i : ℕ => if a i then 1/(i:ℝ) else 0)

def DyadicEstimate :=
  ∀ a : ℕ → Bool, Thin a → Irrational (subsum a) → ∀ᶠ i : ℕ in atTop,
    ∀ p : ℤ, q (2*i) < |subsum a - (p:ℝ)*q i|

def Endless (b : ℕ → Bool) := ∀ l, ∃ i, l < i ∧ b i = true

def Apart (a b : ℕ → Bool) := ∀ i, b i = true → a i = false

def Repeats (L : ℕ → Prop) :=
  ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ ∀ x : ℝ, 0 < x → x < ε →
    ∃ a b : ℕ → Bool, Endless a ∧ x = subsum a + subsum b ∧ Rare b ∧
      (∀ i, b i = true → a i = true ∧ L i) ∧
        ∀ i j, b i = true → b j = true → i < j → (i:ℝ)^(1+δ) < j

def Continuum (L : ℕ → Prop) :=
  ∀ (a : ℕ → Bool) (h : ℕ), ∃ f : (ℕ → Bool) → ℕ → Bool,
    Function.Injective (fun c => subsum (f c)) ∧
    ∀ c, (∀ i ≤ h, f c i = a i) ∧ Endless (f c) ∧ Liouville (subsum (f c)) ∧
      SparseDigits L (subsum (f c)) ∧ ¬Thin (f c)

namespace Trial

def tally (L : ℕ → Prop) (X : ℕ) := ((Ioc 0 X).filter L).card

def Quadratic (L : ℕ → Prop) : Prop :=
  ∃ C : ℕ, ∀ X : ℕ, tally L X ≤ C*(Nat.log 2 X+1)^2

end Trial

open Trial

theorem common_repeats (hp : PrimeEstimate) :
    ∃ L, Quadratic L ∧ Repeats L := by
  sorry

theorem listed (hp : PrimeEstimate) (dy : DyadicEstimate) :
    Continuum Nat.Prime ∧ Continuum IsSquare ∧
    (∃ L, Quadratic L ∧ Continuum L ∧ Repeats L) := by
  sorry

theorem signed (hp : PrimeEstimate) (dy : DyadicEstimate)
    (x : ℚ) (hx : 0 < x) (hl : (x:ℝ) < W) (hd : Even x.den) :
    ∃ a b, Apart a b ∧ Endless a ∧ Endless b ∧ Liouville (subsum a) ∧ Liouville (subsum b) ∧
      (x:ℝ) = subsum a - subsum b := by
  sorry

end RareRepeats
