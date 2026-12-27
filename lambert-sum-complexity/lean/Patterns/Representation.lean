module
public import Patterns.Masks

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}
variable [Fintype ι]
variable {p : ι → Finset ℕ} {H : ℕ} {A : Set ℕ} {U V : Finset ℕ}

abbrev Slice (U : Finset ℕ) (r : ℕ) := ↥(U.powersetCard r)

def entry (A : Set ℕ) (a : ℕ) (U V : Finset ℕ) : ℂ :=
  if a*bulk U*bulk V ∈ A then 1 else 0

def table (A : Set ℕ) (a : ℕ) (U V : Finset ℕ) (r t : ℕ) :
    Matrix (Slice U r) (Slice V t) ℂ := Matrix.of fun x y => entry A a x.val y.val

def reading (A : Set ℕ) (a : ℕ) (U V : Finset ℕ) (r t : ℕ) :=
  project Subtype.val Subtype.val (table A a U V r t)

def parameters (p : ι → Finset ℕ) (H : ℕ)
    (f g : Fin n → Finset ℕ → ℂ) (w : Fin m → Finset ℕ × ℂ) : fields p H m n → ℂ
  | .inl (j,.inl x) => f j x.val
  | .inl (j,.inr y) => g j y.val
  | .inr (j,none) => (w j).2
  | .inr (j,some q) => bit (w j).1 q.val

lemma left_keep (P : Finset ℕ) (hu : ∀ q ∈ U, q ≤ H) :
    keep P U = keep (low H P) U := by
  have h : Disjoint P U ↔ Disjoint (low H P) U :=
    ⟨fun h => h.mono_left (low_sub _ _),fun h => disjoint_left.mpr fun q he ht =>
      disjoint_left.mp h (mem_filter.mpr ⟨he,hu q ht⟩) ht⟩
  simp [keep,h]

lemma right_keep (P : Finset ℕ) (hu : ∀ q ∈ U, H < q) :
    keep P U = keep (high H P) U := by
  have h : Disjoint P U ↔ Disjoint (high H P) U :=
    ⟨fun h => h.mono_left (high_sub _ _),fun h => disjoint_left.mpr fun q he ht =>
      disjoint_left.mp h (mem_filter.mpr ⟨he,hu q ht⟩) ht⟩
  simp [keep,h]

theorem represent (p : ι → Finset ℕ) (hu : ∀ q ∈ U, q ≤ H) (hv : ∀ q ∈ V, H < q)
    (h : ¬ Resistant (table A a U V r t) m n) :
    ∃ y : fields p H m n → ℂ, ∀ {σ : Type} (tag : fields p H m n → σ) (x : σ → ℂ),
      (∀ i, x (tag i) = y i) → ∀ i, eval x (formula p H m n tag i) =
        reading A a U V r t (p i) := by
  unfold Resistant at h
  push Not at h
  obtain ⟨M,he,hr⟩ := h
  obtain ⟨w,hw⟩ := corrections Subtype.val Subtype.val _ M he
  obtain ⟨f,g,hg⟩ := projected Subtype.val Subtype.val M hr
  refine ⟨parameters p H f g w,fun tag x hx i => ?_⟩
  have hmul := hg (p i) (low H (p i)) (high H (p i))
    (fun u => left_keep _ (fun q hq => hu q ((mem_powersetCard.mp u.property).1 hq)))
    (fun v => right_keep _ (fun q hq => hv q ((mem_powersetCard.mp v.property).1 hq)))
  rw [reading,hw,hmul]
  simp only [formula,map_add,map_sum,map_mul,map_prod,apply_ite (eval x),eval_X,map_one,hx,
    parameters,mask]

end Rigidity

end Patterns
