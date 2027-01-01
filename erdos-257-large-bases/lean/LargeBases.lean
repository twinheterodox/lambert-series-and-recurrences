module

public import LargeBases.Counting

@[expose] public section
namespace LargeBases
open Real Finset Filter
open scoped Classical

/-- The series converges for bounded multiplicities. Index zero contributes zero. -/
theorem convergence (b M : ℕ) (hb : 2 ≤ b) (f : ℕ → ℕ) (hf : ∀ d, f d ≤ M) :
    Summable (fun d : ℕ => (f d:ℝ) / ((b:ℝ)^d - 1)) := by
  exact converges hb hf

/-- Theorem 1 with a bound uniform in the multiplicity. -/
theorem bounded_copies :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b M : ℕ, 2 ≤ b → 0 < M → B*M < b →
      ∀ f : ℕ → ℕ, (∀ d, f d ≤ M) → (Function.support f).Infinite →
        Irrational (∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) := by
  obtain ⟨B,hB,hu⟩ := uniform
  refine ⟨B,hB,?_⟩
  intro b M hb _ h f hf hi
  by_contra hr
  exact h.not_ge (hu f b M ⟨hb,hf,hi,hr⟩)

/-- The infinite single-copy selection in Theorem 1. -/
theorem single_copy :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B < b → ∀ A : Set ℕ, A.Infinite → 0 ∉ A →
      Irrational (∑' d : A, 1 / ((b:ℝ)^(d:ℕ) - 1)) := by
  obtain ⟨B,hB,hu⟩ := bounded_copies
  refine ⟨B,hB,?_⟩
  intro b hb A hi _
  let f := A.indicator (fun _ => (1:ℕ))
  have hs : (Function.support f).Infinite := hi.mono (by
    intro d hd
    change f d ≠ 0
    simp [f,hd])
  have hf (d) : f d ≤ 1 := by
    unfold f
    rw [Set.indicator_apply]
    split <;> omega
  have he : (∑' d : A, 1 / ((b:ℝ)^(d:ℕ) - 1)) =
      ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1) := by
    rw [tsum_subtype A (fun d : ℕ => 1 / ((b:ℝ)^d - 1))]
    apply tsum_congr
    intro d
    by_cases hd : d ∈ A <;> simp [f,hd]
  rw [he]
  exact hu b 1 (by omega) (by decide) (by simpa) f hf hs

/-- A fixed positive fraction of the base is allowed, after rounding down. -/
theorem linear_copies :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, 2 ≤ b → ∀ f : ℕ → ℕ,
      (∀ d, f d ≤ ⌊δ*b⌋₊) → (Function.support f).Infinite →
        Irrational (∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) := by
  obtain ⟨B,hB,hu⟩ := uniform
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  let δ := 1/(2*(B:ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro b hb f hf hi
  by_contra hr
  have hh := hu f b ⌊δ*b⌋₊ ⟨hb,hf,hi,hr⟩
  have h1 := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [Nat.cast_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp.le)
  rw [show B*(δ*b) = (b:ℝ)/2 by unfold δ; field_simp] at h2
  linarith [show (2:ℝ) ≤ b by exact_mod_cast hb]

/-- Theorem 2. Squarefreeness makes the h prime factors of w distinct. -/
theorem fixed_layer :
    ∃ r A : ℕ, ∃ C β : ℝ, 0 < r ∧ 0 < A ∧ 0 < C ∧ 0 < β ∧
      ∀ b : ℕ, 2 ≤ b → ∀ f : ℕ → ℕ, (∀ d, f d ≤ b) → (Function.support f).Infinite →
      (∃ q : ℚ, (q:ℝ) = ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) →
      ∃ c h : ℕ, 0 < c ∧ c ≤ A ∧ 0 < h ∧ c.primeFactorsList.length + h ≤ r ∧
      ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
        x * exp (-C * (log (log x))^2) ≤
          (((Icc 1 x).filter fun d => x < 2*d ∧ 0 < f d ∧ ∃ w : ℕ, d = c*w ∧
            Squarefree w ∧ w.primeFactorsList.length = h ∧
            ∀ p : ℕ, p.Prime → p ∣ w → (x:ℝ)^β < p).card:ℝ) := by
  obtain ⟨r,A,C,β,hr,hA,hC,hβ,hs⟩ := quantitative
  refine ⟨r,A,C,β,hr,hA,hC,hβ,?_⟩
  intro b hb f hf hi hq
  obtain ⟨c,h,hc,ha,hh,hl,hd⟩ := hs f b ⟨hb,hf,hi,fun he => he hq⟩
  exact ⟨c,h,hc,ha,hh,hl,frequently_atTop.mp hd⟩

/-- The same total prime count works for every positive epsilon. -/
theorem fixed_prime_count :
    ∃ r : ℕ, 0 < r ∧ ∀ b : ℕ, 2 ≤ b → ∀ f : ℕ → ℕ, (∀ d, f d ≤ b) →
      (Function.support f).Infinite →
      (∃ q : ℚ, (q:ℝ) = ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d - 1)) →
      ∃ s : ℕ, 0 < s ∧ s ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧
        (x:ℝ)^(1-ε) <
          (((Icc 1 x).filter fun d => x < 2*d ∧ 0 < f d ∧ d.primeFactorsList.length = s).card:ℝ) := by
  obtain ⟨r,A,C,β,hr,_,_,_,hs⟩ := quantitative
  refine ⟨r,hr,?_⟩
  intro b hb f hf hi hq
  obtain ⟨c,h,hc,_,hh,hl,hd⟩ := hs f b ⟨hb,hf,hi,fun he => he hq⟩
  exact ⟨_,Nat.add_pos_right _ hh,hl,fun _ he => frequently_atTop.mp (hd.many hc he)⟩

end LargeBases
