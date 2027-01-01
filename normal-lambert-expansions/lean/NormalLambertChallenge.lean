module
public import Mathlib

@[expose] public section
open Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

namespace LargeBases
def value (f : ℕ → ℕ) (b : ℕ) : ℝ := ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d-1)
end LargeBases

namespace NormalLambert
open LargeBases

abbrev Row := ℕ → ℕ
def Digits (q : ℕ) (a : ℕ → ℕ) : Prop := a 0 = 0 ∧ ∀ i, a i < q
def Block (a : ℕ → ℕ) (s : ℕ) (u : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j < s, a (n + 1 + j) = u j
def Normal (q : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ u : ℕ → ℕ, (∀ j < s, u j < q) →
    Tendsto (fun N : ℕ => (((range N).filter (Block a s u)).card : ℝ) / N)
      atTop (𝓝 ((1 / (q : ℝ)) ^ s))
def remainder (b : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' i : ℕ, (a (n + 1 + i) : ℝ) / (b : ℝ) ^ (i + 1)
def code (b : ℕ) (a : ℕ → ℕ) : ℝ := remainder b a 0
def w (b n : ℕ) : ℝ := 1 / ((b:ℝ)^n - 1)
def mass (b n : ℕ) : ℝ := ∑' j : ℕ, w b (n+(j+1))
def width (b q n : ℕ) : ℝ := ((q:ℝ) - 1) * mass b n
def exponent (q k : ℕ) : ℝ := Real.log k / Real.log q
def fiber (b q : ℕ) (x : ℝ) : Set ℝ :=
  {z | ∃ f, Digits q f ∧ value f b = x ∧ code q f = z}
def exceptional (b q : ℕ) (x : ℝ) : Set ℝ :=
  {z | ∃ f, Digits q f ∧ value f b = x ∧ code q f = z ∧ ¬Normal q f}
def observations (U : Set ℕ) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (· ∈ U)
def Sparse (h : ℝ → ℝ) (U : Set ℕ) : Prop :=
  U.Infinite ∧ 0 ∉ U ∧ ∀ᶠ X in atTop, ((observations U X).card:ℝ) ≤ h X
def signed (b : ℕ) (c : ℕ → ℤ) : ℝ := ∑' i : ℕ, (c i:ℝ)/((b:ℝ)^i-1)
def limited (M : ℕ) (c : ℕ → ℤ) := ∀ i, |c i| ≤ M
def restrictOff (U : Set ℕ) (c : ℕ → ℤ) (n : ℕ) := if n ∈ U then 0 else c n

theorem dimension {k b : ℕ} {x : ℝ} (hb : 2 ≤ b) (hk : 2 ≤ k) (hx : 0 < x) (hu : x < width b (b*k) 0) :
    0 < μH[exponent (b*k) k] (fiber b (b*k) x) ∧
    μH[exponent (b*k) k] (fiber b (b*k) x) < ⊤ ∧
    dimH (fiber b (b*k) x) = ENNReal.ofReal (exponent (b*k) k) := by
  sorry

theorem normality {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) :
    μH[exponent (b*k) k] (exceptional b (b*k) x) = 0 := by
  sorry

theorem half :
    ∃ F : (ℕ → Bool) → Row, Function.Injective F ∧
      ∀ i, Digits 4 (F i) ∧ value (F i) 2 = 1/2 ∧ Normal 4 (F i) := by
  sorry

theorem ordinary {b q : ℕ} {a : ℕ → ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (ha : Digits q a) (hn : Normal q a) :
    Irrational (code b a) := by
  sorry

theorem recovery (h : ℝ → ℝ) (hh : Tendsto h atTop atTop) :
    ∃ U, Sparse h U ∧ 2 ∈ U ∧
      ∀ a a', Digits 4 a → Digits 4 a' → value a 2 = value a' 2 →
        (∀ n ∈ U, a n = a' n) → a = a' := by
  sorry

theorem deletion {h : ℝ → ℝ} (hh : Tendsto h atTop atTop) :
    ∃ U, Sparse h U ∧ 2 ∈ U ∧
      (∀ a a', Digits 4 a → Digits 4 a' → value a 2 = value a' 2 →
        (∀ n ∈ U, a n = a' n) → a = a') ∧
      ∀ (b M : ℕ) c, 2 ≤ b → limited M c → {n | n ∉ U ∧ c n ≠ 0}.Infinite →
        Summable (fun i : ℕ => (restrictOff U c i:ℝ)/((b:ℝ)^i-1)) ∧
        Transcendental ℚ (signed b (restrictOff U c)) := by
  sorry

end NormalLambert
end
