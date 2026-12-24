module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section
namespace PrimeWords
open Finset

/-- Equal-projection fibers cancel precisely when their signed sums against all
integer-valued tests vanish. A singleton indicator isolates any chosen fiber. -/
def rows (H L : ℤ) (n : ℕ) (P : ℤ → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u v s : ι → ℤ),
    Fintype.card ι = n ∧ Function.Injective u ∧
    (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ v i ≤ L*u i ∧ (s i = 1 ∨ s i = -1)) ∧
    (∃ i, u i = 0 ∧ v i = 0 ∧ s i = 1) ∧
    (∀ k, P k → ∀ f : ℤ → ℤ, (∑ i, s i * f (k*u i - v i)) = 0) ∧
    (∀ k, L < k → k ≤ H → Function.Injective (fun i => k*u i - v i))

def x (i : Fin 6) : ℤ := if i.val ≤ 2 then i.val else (i.val:ℤ)+1
def y (i : Fin 6) : ℤ := match i with
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 10 | 4 => 8 | 5 => 12
def sign (i : Fin 6) : ℤ := if i.val = 0 ∨ i.val = 3 ∨ i.val = 4 then 1 else -1

theorem combine {H A L : ℤ} (ha : A ≤ L) {m n : ℕ} {P Q R : ℤ → Prop}
    (p : rows H A m P) (q : rows H L n Q) (r : ∀ k, R k → P k ∨ Q k) :
    rows H L (m*n) R := by
  sorry

theorem six (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 6 (fun k => k-t=1 ∨ k-t=2 ∨ k-t=4) := by
  sorry

theorem twelve (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 12 (fun k => t < k ∧ k ≤ t+4) := by
  sorry

theorem compressed (g : ℕ) (H : ℤ) :
    rows H (4*g) (12^g) (fun k => 1 ≤ k ∧ k ≤ 4*g) := by
  sorry

theorem isolate (d t : ℕ) (E : Finset (Fin d → ℕ)) (w : (Fin d → ℕ) → ℤ)
    (all : (fun _ => 1) ∈ E) (deg : ∀ e ∈ E, ∑ i, e i ≤ d) :
    (∑ I ∈ (univ : Finset (Fin d)).powerset, (-1:ℤ)^I.card *
      ∑ e ∈ E, w e * ∏ i, (Nat.choose (if i ∈ I then 0 else t) (e i) : ℤ)) =
    w (fun _ => 1)*(t:ℤ)^d := by
  sorry


noncomputable section
open scoped Classical
variable {α : Type} {χ : ℕ → Option α} {b C R : ℕ} {f : ℕ → ℤ}

def Rich (χ : ℕ → Option α) := ∀ a, {p : ℕ | p.Prime ∧ χ p = some a}.Infinite

def word (χ : ℕ → Option α) (P : Finset ℕ) :=
  (P.sort (· ≤ ·)).filterMap χ

def reads (χ : ℕ → Option α) (x : List α) (S : Finset ℕ) :=
  (S.sort (· ≤ ·)).map χ = x.map some

structure Sparse (f : ℕ → ℤ) (R C : ℕ) : Prop where
  composite : ∀ e, f e ≠ 0 → 1 < e ∧ ¬e.Prime
  order : ∀ e, f e ≠ 0 → e.primeFactorsList.length ≤ R
  weight : ∀ e, |f e| ≤ C
  finite : ∀ p : ℕ, p.Prime → {e : ℕ | p ∣ e ∧ f e ≠ 0}.Finite

def contribution (f : ℕ → ℤ) (y : ℕ) : ℤ := ∑ e ∈ y.divisors, f e

def layer (χ : ℕ → Option α) (x : List α) (m : ℕ) :=
  Squarefree m ∧ reads χ x m.primeFactors

def layerWeight (χ : ℕ → Option α) (x : List α) (m : ℕ) : ℤ :=
  if layer χ x m then 1 else 0

def lambert (b : ℕ) (f : ℕ → ℤ) : ℝ :=
  ∑' m : ℕ, (f m:ℝ) / ((b:ℝ)^m-1)

theorem expansion (hb : 2 ≤ b) (h : ∀ m, |f m| ≤ C) :
    Summable (fun m : ℕ => (f m:ℝ) / ((b:ℝ)^m-1)) ∧
    HasSum (fun i => (contribution f (i+1):ℝ) / (b:ℝ)^(i+1)) (lambert b f) := by
  sorry

def ordered (χ : ℕ → Option α) (b : ℕ) (x : List α) :=
  lambert b (layerWeight χ x)

theorem ordered_formula (hb : 2 ≤ b) (χ : ℕ → Option α) (x : List α) :
    ordered χ b x =
      ∑' m : ℕ, if layer χ x m then 1 / ((b:ℝ)^m-1) else 0 := by
  sorry

section
variable [DecidableEq α]

def hits : List α → List α → ℕ
  | _, [] => 1
  | [], _::_ => 0
  | a::s, b::t => hits s (b::t) + if a = b then hits s t else 0

end

theorem layer_digits [DecidableEq α] (χ : ℕ → Option α) (x : List α)
    {n : ℕ} (hn : n ≠ 0) :
    contribution (layerWeight χ x) n = (hits (word χ n.primeFactors) x:ℤ) := by
  sorry

theorem joint_rationality (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (I : Finset (List α)) (q : List α → ℚ) (hn : ∀ x ∈ I, x ≠ []) :
    (∃ r : ℚ, (∑ x ∈ I, (q x:ℝ)*ordered χ b x)+lambert b f = r) ↔
      (∀ x ∈ I, q x = 0) ∧ (Function.support f).Finite := by
  sorry

def family (χ : ℕ → Option α) (b : ℕ) (x : List α) :=
  if x = [] then (1:ℝ) else ordered χ b x

theorem independent (hb : 2 ≤ b) (hc : Rich χ) : LinearIndependent ℚ (family χ b) := by
  sorry

theorem adjoin (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (hi : (Function.support f).Infinite) :
    LinearIndependent ℚ (fun o : Option (List α) => o.casesOn' (lambert b f) (family χ b)) := by
  sorry

theorem different_orders (hb : 2 ≤ b) (hc : Rich χ) {u v : List α}
    (hu : u ≠ []) (hv : v ≠ []) (hn : u ≠ v) :
    Irrational (ordered χ b u - ordered χ b v) := by
  sorry

theorem red_blue (hb : 2 ≤ b) (hc : Rich χ) {r a : α} (hn : r ≠ a) :
    Irrational (ordered χ b [r,a] - ordered χ b [a,r]) := by
  sorry

def flag (A : Set ℕ) (m : ℕ) : ℤ := if m ∈ A then 1 else 0

def consecutive (i : ℕ) :=
  Nat.nth Nat.Prime (2*i) * Nat.nth Nat.Prime (2*i+1)

theorem signed_criterion (hb : 2 ≤ b) (hf : Sparse f R C) :
    (∃ r : ℚ, lambert b f = r) ↔ (Function.support f).Finite := by
  sorry

theorem difference_criterion (hb : 2 ≤ b) (A B : Set ℕ)
    (hc : ∀ m ∈ symmDiff A B, 1 < m ∧ ¬m.Prime)
    (hr : ∀ m ∈ symmDiff A B, m.primeFactorsList.length ≤ R)
    (hl : ∀ p : ℕ, p.Prime → {m : ℕ | p ∣ m ∧ m ∈ symmDiff A B}.Finite) :
    (∃ r : ℚ, lambert b (flag A) - lambert b (flag B) = r) ↔ (symmDiff A B).Finite := by
  sorry

theorem consecutive_adjoin (hb : 2 ≤ b) (hc : Rich χ) :
    LinearIndependent ℚ (fun o : Option (List α) =>
      o.casesOn' (∑' i : ℕ, 1/((b:ℝ)^consecutive i-1)) (family χ b)) := by
  sorry

def binary (p : ℕ) : Option Bool :=
  if p%4 = 1 then some true else if p%4 = 3 then some false else none

def residues (m p : ℕ) : Option {a : ℕ // a < m ∧ a.Coprime m} :=
  if h : p%m < m ∧ (p%m).Coprime m then some ⟨p%m,h⟩ else none

theorem nontrivial (hb : 2 ≤ b) (hc : Rich χ)
    (I : Finset (List α)) (q : List α → ℚ) (hn : ∀ x ∈ I, x ≠ [])
    (hx : ∃ x ∈ I, q x ≠ 0) :
    Irrational (∑ x ∈ I, (q x:ℝ)*ordered χ b x) := by
  sorry

theorem modulo_four :
    Irrational (ordered binary 2 [true,false] - ordered binary 2 [false,true]) := by
  sorry

theorem arithmetic_words (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m) :
    LinearIndependent ℚ (family (residues m) b) := by
  sorry

namespace Example
open Filter Topology

def band (m n : ℕ) := (Ioc m n).filter Nat.Prime

def stop (m : ℕ) : ℕ := sInf {n : ℕ | 1 ≤ ∑ i ∈ band m n, 1/(i:ℝ)}

def cut : ℕ → ℕ
  | 0 => 0
  | i+1 => stop (cut i)

def primes (i : ℕ) := band (cut i) (cut (i+1))

def pairs (i : ℕ) := primes (2*i) ×ˢ primes (2*i+1)

def products (i : ℕ) := (pairs i).image (fun x => x.1*x.2)

def E := {n | ∃ i, n ∈ products i}

theorem first (i n : ℕ) (h : n < cut (i+1)) :
    ∑ p ∈ band (cut i) n, 1/(p:ℝ) < 1 := by
  sorry

theorem mass (i : ℕ) : 1 ≤ ∑ p ∈ primes i, 1/(p:ℝ) := by
  sorry

theorem available (m : ℕ) : ∃ n, 1 ≤ ∑ i ∈ band m n, 1/(i:ℝ) := by
  sorry

def weights (m : ℕ) : ℤ :=
  if h : m ∈ E then (-1)^(Classical.choose (show ∃ i, m ∈ products i from h)) else 0

theorem alternate {i m : ℕ} (h : m ∈ products i) : weights m = (-1)^i := by
  sorry

theorem active : Function.support weights = E := by
  sorry

theorem sparse : Sparse weights 2 1 := by
  sorry

theorem divergent : ¬Summable (E.indicator fun m => (1:ℝ)/m) := by
  sorry

theorem with_family {α : Type} {χ : ℕ → Option α} {b : ℕ}
    (hb : 2 ≤ b) (hc : Rich χ) :
    LinearIndependent ℚ (fun o : Option (List α) =>
      o.casesOn' (lambert b weights) (family χ b)) := by
  sorry

def count (T n : ℕ) := #(n.divisors.filter fun m => T < m ∧ m ∈ E)

theorem fractional (T : ℕ) {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x < (1-Real.exp (-1))^2) :
    ∀ᶠ X : ℕ in atTop, x < (∑ n ∈ Icc 1 X, (count T n:ℝ)^a)/(X:ℝ) := by
  sorry

end Example

end

end PrimeWords
