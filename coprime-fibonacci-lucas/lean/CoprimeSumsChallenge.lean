module
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section
noncomputable section
namespace CoprimeSums
open Real IntermediateField Finset
open scoped goldenRatio Classical

abbrev K := ℚ⟮(√5 : ℝ)⟯

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas (n+1) + lucas n

def kernel (z a b : ℝ) := (a*z+b*z^3)/(1-z^4)
def term (n : ℕ) (u v : ℝ) := u / n.fib + v / lucas n

def family (u v : ℕ → ℝ) : Prop :=
  (∀ n, u n ∈ K ∧ v n ∈ K) ∧ (Set.range fun n => (u n, v n)).Finite

def active (S : Set ℕ) (u v : ℕ → ℝ) := {n ∈ S | u n ≠ 0 ∨ v n ≠ 0}

def oddPart (S : Set ℕ) := {n ∈ S | Odd n}

def expanded (T : Set ℕ) (a b : ℕ → ℝ) (n : ℕ) :=
  if n ∈ T then kernel (φ⁻¹ ^ n) (a n) (b n) else 0

/-- The period-four input from Theorem 3 at the golden ratio, with only odd powers
in the numerator. It includes absolute convergence of the real series. -/
def periodicInput (T : Set ℕ) : Prop :=
  ∀ a b, family a b → Summable (expanded T a b) ∧
    ((∑' n, expanded T a b n) ∈ K ↔ (active T a b).Finite)

def weighted (S : Set ℕ) (u v : ℕ → ℝ) (n : ℕ) :=
  if n ∈ S then term n (u n) (v n) else 0

open scoped ComplexConjugate

section

theorem lucas_formula (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  sorry

theorem binet {n : ℕ} (hn : Odd n) (u v : ℝ) :
    term n u v = kernel (φ⁻¹^n) (v+√5*u) (v-√5*u) := by
  sorry

theorem even_exception {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) :
    {n ∈ S | Even n}.Subsingleton := by
  sorry

theorem weighted_criterion {S : Set ℕ} (hs : S.Pairwise Nat.Coprime)
    {u v : ℕ → ℝ} (hu : family u v) :
    Summable (weighted S u v) ∧
      ((∑' n, weighted S u v n) ∈ K ↔ (active S u v).Finite) := by
  sorry

theorem independence {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite)
    (r u v : ℝ) (hr : r ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (eq : r + u*(∑' n : ℕ, if n ∈ S then (1:ℝ)/n.fib else 0) +
      v*(∑' n : ℕ, if n ∈ S then (1:ℝ)/lucas n else 0) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  sorry

theorem recover {F : Type} [Field F] (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) (A : ℕ → ℕ → F)
    (diag : ∀ d ∈ D, A d d ≠ 0) (x y : ℕ → F)
    (rows : ∀ d ∈ D, (∑ e ∈ D with d ∣ e, A d e*x e) =
      ∑ e ∈ D with d ∣ e, A d e*y e) :
    ∀ d ∈ D, x d = y d := by
  sorry

theorem record_bound {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
    (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) (A : ℕ → ℕ → F)
    (diag : ∀ d ∈ D, A d d ≠ 0) (counts : X → ℕ → F)
    (sep : ∀ x y, (∀ d ∈ D, counts x d = counts y d) → x = y)
    (record : X → Y) (decode : Y → ℕ → F)
    (eq : ∀ x d, d ∈ D → decode (record x) d =
      ∑ e ∈ D with d ∣ e, A d e * counts x e) :
    Fintype.card X ≤ Fintype.card Y := by
  sorry

end

section

def selected (S : Set ℕ) (p : ℕ → Bool) (n : ℕ) : ℝ :=
  if n ∈ S then (if p n then (n.fib:ℝ)⁻¹ else (lucas n:ℝ)⁻¹) else 0

theorem choice_sum {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (p : ℕ → Bool) :
    Summable (selected S p) := by
  sorry

theorem choices {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (p t : ℕ → Bool) :
    ((∑' n, selected S p n) - (∑' n, selected S t n)) ∈ K ↔
      {n ∈ S | p n ≠ t n}.Finite := by
  sorry

end

section
variable {I : Type} {S : Set ℕ}

theorem simultaneous (hs : S.Pairwise Nat.Coprime) (D : Finset I) (T : I → Set ℕ)
    (hsub : ∀ i ∈ D, T i ⊆ S) (hi : ∀ i ∈ D, (T i).Infinite)
    (hp : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (T i ∩ T j).Finite)
    (r : ℝ) (u v : I → ℝ) (hr : r ∈ K) (hu : ∀ i ∈ D, u i ∈ K) (hv : ∀ i ∈ D, v i ∈ K)
    (he : r + ∑ i ∈ D, (u i * (∑' n : ℕ, if n ∈ T i then (n.fib:ℝ)⁻¹ else 0) +
      v i * (∑' n : ℕ, if n ∈ T i then (lucas n:ℝ)⁻¹ else 0)) = 0) :
    r = 0 ∧ ∀ i ∈ D, u i = 0 ∧ v i = 0 := by
  sorry

end

section

theorem golden_input {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) :
    periodicInput (oddPart S) := by
  sorry

end

section

structure Base {F : Type} [Field F] (σ : F →+* ℂ) (α : F) : Prop where
  integral : IsIntegral ℤ α
  large : 1 < ‖σ α‖
  other : ∀ τ : F →+* ℂ, ‖τ α‖ < 1 ∨ τ = σ ∨ ∀ z, τ z = conj (σ z)

end

section
variable {F : Type} [Field F]

def block (α : F) (q n : ℕ) (c : ℕ → F) : F :=
  (∑ i ∈ Icc 1 q, c (i % q) * α⁻¹^(n*i)) / (1-α⁻¹^(n*q))

def lambert (σ : F →+* ℂ) (α : F) (S : Set ℕ) (q : ℕ) (c : ℕ → ℕ → F) (n : ℕ) : ℂ :=
  if n ∈ S then σ (block α q n (c n)) else 0

def used (S : Set ℕ) (q : ℕ) (c : ℕ → ℕ → F) : Set ℕ :=
  {n ∈ S | ∃ i < q, c n i ≠ 0}

end

section
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ} {q : ℕ} {c : ℕ → ℕ → F}

theorem periodic [NumberField F] (h : Base σ α) (hq : 0 < q) (hc : (Set.range c).Finite)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) :
    Summable (lambert σ α S q c) ∧
      ((∑' n, lambert σ α S q c n) ∈ Set.range σ ↔ (used S q c).Finite) := by
  sorry

end

section

def pisot (x : ℂ) : Prop :=
  IsIntegral ℤ x ∧ 1 < ‖x‖ ∧ ∀ τ : ℚ⟮x⟯ →+* ℂ,
    ‖τ (AdjoinSimple.gen ℚ x)‖ < 1 ∨ τ (AdjoinSimple.gen ℚ x) = x ∨
      τ (AdjoinSimple.gen ℚ x) = conj x

theorem generated {x : ℂ} (h : pisot x) :
    Base ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) := by
  sorry

theorem fieldCriterion {x : ℂ} (h : pisot x) {q : ℕ} (hq : 0 < q)
    {c : ℕ → ℕ → ℚ⟮x⟯} (hc : (Set.range c).Finite) {S : Set ℕ}
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) :
    Summable (lambert ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) S q c) ∧
      ((∑' n, lambert ℚ⟮x⟯.val.toRingHom (AdjoinSimple.gen ℚ x) S q c n) ∈ ℚ⟮x⟯ ↔
        (used S q c).Finite) := by
  sorry

end

section
variable {F : Type} [Field F] {σ : F →+* ℂ} {α δ : F}

def seqU (α δ : F) (n : ℕ) := (α^n-(δ/α)^n)/(α-δ/α)

def seqV (α δ : F) (n : ℕ) := α^n+(δ/α)^n

theorem seq_nonzero (h : Base σ α) (hd : δ = 1 ∨ δ = -1) {n : ℕ} (hn : 0 < n) :
    seqU α δ n ≠ 0 ∧ seqV α δ n ≠ 0 := by
  sorry

end

section
variable {F : Type} [Field F] {σ : F →+* ℂ} {α δ : F} {S : Set ℕ}

def combined (σ : F →+* ℂ) (α δ : F) (S : Set ℕ) (u v : ℕ → F) (n : ℕ) :=
  if n ∈ S then σ (u n / seqU α δ n + v n / seqV α δ n) else 0

def recip (σ : F →+* ℂ) (S : Set ℕ) (a : ℕ → F) (n : ℕ) :=
  if n ∈ S then (σ (a n))⁻¹ else 0

theorem lucas_weights [NumberField F] (h : Base σ α) (hd : δ = 1 ∨ δ = -1)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime)
    {u v : ℕ → F} (hf : (Set.range fun n => (u n,v n)).Finite) :
    Summable (combined σ α δ S u v) ∧
      ((∑' n, combined σ α δ S u v n) ∈ Set.range σ ↔ {n ∈ S | u n ≠ 0 ∨ v n ≠ 0}.Finite) := by
  sorry

theorem lucas_independent [NumberField F] (h : Base σ α) (hd : δ = 1 ∨ δ = -1)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite)
    (r u v : F) (he : σ r + σ u*(∑' n, recip σ S (seqU α δ) n) +
      σ v*(∑' n, recip σ S (seqV α δ) n) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  sorry

end

section
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

def divisorTally (S : Set ℕ) (u k : ℕ) :=
  #((Icc 1 k).filter fun n => n ∈ S ∧ n ∣ k ∧ n%4 = u)

def coefficient (S : Set ℕ) (j k : ℕ) :=
  (if k%4 = j%4 then divisorTally S 1 k else 0) +
  (if k%4 = (j+2)%4 then divisorTally S 3 k else 0)

def generating (S : Set ℕ) (x : ℂ) (j k : ℕ) : ℂ := coefficient S j k * (x⁻¹)^k

theorem four_independent [NumberField F] (h : Base σ α) (ho : ∀ n ∈ S, Odd n)
    (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite) (r : F) (a : ℕ → F)
    (he : σ r + ∑ j ∈ Icc 1 4, σ (a j)*(∑' k, generating S (σ α) j k) = 0) :
    r = 0 ∧ ∀ j ∈ Icc 1 4, a j = 0 := by
  sorry

end

section
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

def lambertValue (S : Set ℕ) (x : ℂ) := ∑' n : ℕ, if n ∈ S then (x^n-1)⁻¹ else 0

theorem powers_independent [NumberField F] (h : Base σ α) (hp : ∀ n ∈ S, 0 < n)
    (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite) (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d)
    (r : F) (a : ℕ → F) (he : σ r + ∑ d ∈ D, σ (a d)*lambertValue S (σ α^d) = 0) :
    r = 0 ∧ ∀ d ∈ D, a d = 0 := by
  sorry

end

section

theorem at_two {S : Set ℕ} (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime)
    (hi : S.Infinite) : Irrational (∑' n : ℕ, if n ∈ S then ((2:ℝ)^n-1)⁻¹ else 0) := by
  sorry

end

section

theorem rational_changes {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (p t : ℕ → Bool)
    (hf : {n ∈ S | p n ≠ t n}.Finite) :
    ((∑' n, selected S p n) - (∑' n, selected S t n)) ∈ Set.range (Rat.cast : ℚ → ℝ) := by
  sorry

theorem prime_independence (r u v : ℝ) (hr : r ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (eq : r + u*(∑' n : ℕ, if n.Prime then (1:ℝ)/n.fib else 0) +
      v*(∑' n : ℕ, if n.Prime then (1:ℝ)/lucas n else 0) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  sorry

end

section
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

theorem generating_summable (h : Base σ α) (ho : ∀ n ∈ S, Odd n)
    {j : ℕ} (hj : j ∈ Icc 1 4) : Summable (generating S (σ α) j) := by
  sorry

theorem powers_summable (h : Base σ α) (hp : ∀ n ∈ S, 0 < n) {d : ℕ} (hd : 0 < d) :
    Summable (fun n : ℕ => if n ∈ S then ((σ α ^ d)^n-1)⁻¹ else 0) := by
  sorry

end

end CoprimeSums
