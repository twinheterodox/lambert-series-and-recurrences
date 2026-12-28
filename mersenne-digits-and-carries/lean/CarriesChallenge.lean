module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Dynamics.Ergodic.Action.OfMinimal

@[expose] public section
noncomputable section
namespace Carries
open Filter Topology Finset MeasureTheory
open scoped Classical

def weight (d : ℕ) : ℝ := 1 / (2^d - 1)

def x (A : Set ℕ) := ∑' d, A.indicator weight d

def count (A : Set ℕ) (n : ℕ) : ℕ :=
  #{d ∈ n.divisors | d ∈ A}

def bit (r : ℝ) (m : ℕ) : Prop := 1/2 ≤ Int.fract (2^m * r)

def mean (X : ℕ) (f : ℕ → ℝ) := (∑ m ∈ range X, f m) / X

def freq (X : ℕ) (E : ℕ → Prop) := mean X (fun m => if E m then 1 else 0)

def q (m : ℕ) := (1/2 : ℝ)^m

def err (y r : ℝ) (m : ℕ) := Int.fract (2^m * (y-r))

def Matches (y r : ℝ) : Prop :=
  Tendsto (fun X => freq X (fun m => bit y m ≠ bit r m)) atTop (𝓝 0)

def Rich (A : Set ℕ) := ¬ Summable (({p | p ∈ A ∧ Nat.Prime p} : Set ℕ).indicator
    (fun n => (1:ℝ)/n))

abbrev Space (h a b : ℕ) := ZMod a × (Fin h → ZMod b)

def stamp (a b : ℕ) {h : ℕ} (t : Fin h → ℕ) (A : Set ℕ) (m : ℕ) : Space h a b :=
  (↑(m+1:ℕ),fun i => ↑(count A (m+1+t i)))

def Uniform (A : Set ℕ) : Prop :=
  ∀ (h a b : ℕ) [NeZero a] [NeZero b] (t : Fin h → ℕ), Function.Injective t →
    ∀ u : Space h a b, Tendsto (fun X => freq X (fun m => stamp a b t A m = u))
      atTop (𝓝 (1/((a:ℝ)*b^h)))

def Words (A : Set ℕ) : Prop :=
  ∀ (h b : ℕ) [NeZero b] (w : Fin h → ZMod b),
    Tendsto (fun X => freq X (fun m => ∀ i : Fin h,
      (count A (m+1+i.val) : ZMod b) = w i)) atTop (𝓝 (1/(b:ℝ)^h))

def DensityOne (P : ℕ → Prop) := Tendsto (fun X => freq X (fun m => P (m+1))) atTop (𝓝 1)

def Huge (A : Set ℕ) := ∀ c C : ℝ, 0 < c → 0 < C → ∀ J k : ℕ, 0 < k →
  DensityOne fun m => ∃ s : Finset ℕ, #s = k ∧
    ∀ j ∈ s, J < j ∧ C * (2:ℝ)^(c*j) < count A (m+j)

/-- The profinite integers in the product of all finite residue rings. -/
abbrev Ambient := ∀ n : ℕ, ZMod (n+1)
abbrev integers : Subring Ambient := (⊥ : Subring Ambient).topologicalClosure
abbrev Cut := ↥integers

instance : CompactSpace Cut :=
  isCompact_iff_compactSpace.mp ((⊥ : Subring Ambient).isClosed_topologicalClosure.isCompact)

instance : MeasurableSpace Cut := borel Cut
instance : BorelSpace Cut := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts Cut :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def μ : Measure Cut := Measure.addHaarMeasure whole
instance : μ.IsAddHaarMeasure := by unfold μ; infer_instance
instance : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := whole)⟩

def res (d : ℕ) (hd : 0 < d) : Cut →+* ZMod d := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ n => exact (Pi.evalRingHom _ n).comp integers.subtype

def Hits (d : ℕ) (u : Cut) := ∃ hd : 0 < d, res d hd u = 0

def divisors (A : Set ℕ) (u : Cut) := {d | d ∈ A ∧ Hits d u}

def FiniteCount (A : Set ℕ) := ∀ᵐ u ∂μ, (divisors A u).Finite

def F (A : Set ℕ) (u : Cut) := (divisors A u).ncard

abbrev Phase := UnitAddCircle

def wrap (x : ℝ) : Phase := x

def ρ (x : ℝ) := ‖wrap x‖

def cost (x : ℝ) := ∑' j : ℕ, ρ (q (j+1)*x)

def Factor (Z : Cut → Phase) := Measurable Z ∧ ∀ᵐ u ∂μ, Z (u+1) = Z u + Z u

def observed (A : Set ℕ) (u : Cut) (j : ℕ) := wrap (q (j+1) * F A (u + (↑(j+1:ℕ))))

def joint (y : ℝ) (Z : Cut → Phase) :=
  ∀ f : Cut × Phase → ℝ, Continuous f →
    Tendsto (fun X => mean X (fun m => f (↑(m+1:ℕ),wrap (2^(m+1)*y))))
      atTop (𝓝 (∫ u, f (u,Z u) ∂μ))

def thin (A : Set ℕ) := Tendsto (fun X => freq X (fun m => m+1 ∈ A)) atTop (𝓝 0)

def BallCount (Q : ℕ) (w : ℕ → ℝ) (x : ℝ) : ℕ :=
  {r : ℚ | r.den ≤ Q ∧ |x - (r:ℝ)| < w r.den}.ncard

def moment (C t : ℝ) := t + C*t*Real.sqrt t + t^2

def KMY : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (Q L : ℕ) (w : ℕ → ℝ) (f : ℕ → ℝ),
  1 < Q → 0 < L → (∀ d, 0 < d → d ≤ Q → 0 ≤ w d ∧ 2*d*w d ≤ 1) →
  (∀ m < L, ∀ x : ℝ, m < L*x → L*x < m+1 → f m = BallCount Q w x) →
  mean L (fun m => (f m)^2) ≤ moment C (mean L f)

def Rec (b q : ℕ) (H T : Cut → ℤ) :=
  ∀ᵐ u ∂μ, H (u+1) = b*H u - q*T (u+1)

def HasCarry (b : ℕ) (T : Cut → ℤ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ H : Cut → ℤ, Measurable H ∧ Rec b q H T

def OfValuations (T : Cut → ℤ) :=
  ∃ E : Set Cut, MeasurableSet E ∧ μ Eᶜ = 0 ∧
    ∀ u ∈ E, ∀ v ∈ E, (∀ d, Hits d u ↔ Hits d v) → T u = T v

section
variable {α : Type*}

def table [AddCommMonoid α] (D : ℕ) (f : ℕ → α) (u : Cut) :=
  ∑ d ∈ D.divisors, if Hits d u then f d else 0

end

def FiniteTable (T : Cut → ℤ) := ∃ M, 0 < M ∧ ∃ c : ℕ → ℤ, T =ᵐ[μ] table M c

theorem prescribed_digits (r : ℚ) (D : ℕ) (B : Set ℕ) :
    ∃ A : Set ℕ, (∀ d ∈ A, 0 < d) ∧ A.Infinite ∧
      (∀ d, 0 < d → d ≤ D → (d ∈ A ↔ d ∈ B)) ∧ Liouville (x A) ∧ Rich A ∧
      Tendsto (fun X => mean X (fun m => err (x A) r (m+1))) atTop (𝓝 0) ∧
      Matches (x A) r ∧ Uniform A ∧ Words A := by
  sorry

theorem rational_huge (hk : KMY) (A : Set ℕ) (hi : A.Infinite) (hp : ∀ d ∈ A, 0 < d)
    (hr : ∃ r : ℚ, x A = r) : Huge A := by
  sorry

theorem realize_phase (Z : Cut → Phase) (E : Set ℕ) (hz : Factor Z) (he : FiniteCount E) :
    ∃ A : Set ℕ, (∀ d ∈ A, 0 < d) ∧ A.Infinite ∧ Disjoint A E ∧ thin A ∧
      Liouville (x A) ∧ FiniteCount A ∧ Integrable (fun u => cost (F A u)) μ ∧
      (∀ᵐ u ∂μ, Summable (fun j => ‖observed A u j‖) ∧ HasSum (observed A u) (Z u)) ∧
      joint (x A) Z := by
  sorry

theorem carry_iff_table (hk : KMY) (b : ℕ) (hb : 2 ≤ b) (T : Cut → ℤ)
    (ht : Measurable T) (hv : OfValuations T) :
    HasCarry b T ↔ FiniteTable T := by
  sorry

theorem huge_liouville (hk : KMY) :
    ∃ A : Set ℕ, (∀ d ∈ A, 0 < d) ∧ A.Infinite ∧ thin A ∧ Liouville (x A) ∧
      FiniteCount A ∧ (∀ᵐ u ∂μ, HasSum (observed A u) 0) ∧ joint (x A) (fun _ => 0) ∧ Huge A := by
  sorry

end Carries
