module
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Patterns.Threshold

@[expose] public section
noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}

theorem dimension [Fintype σ] (n : ℕ) :
    Module.finrank ℂ (restrictDegree σ ℂ n) ≤ (n+1)^Fintype.card σ := by
  let J := {f : σ →₀ ℕ | ∀ i, f i ≤ n}
  let g (f : ↥J) (i : σ) : Fin (n+1) := ⟨f.val i,Nat.lt_succ_of_le (f.property i)⟩
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let := Fintype.ofInjective g hg
  change Module.finrank ℂ (restrictSupport ℂ J) ≤ _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ J)]
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_le_of_injective g hg

lemma sum_degree {I : Finset ι} {f : ι → MvPolynomial σ ℂ}
    (h : ∀ i ∈ I, (f i).totalDegree ≤ d) : (∑ i ∈ I, f i).totalDegree ≤ d :=
  (totalDegree_finsetSum I f).trans (Finset.sup_le h)

lemma prod_degree {I : Finset ι} {f : ι → MvPolynomial σ ℂ}
    (h : ∀ i ∈ I, (f i).totalDegree ≤ d) : (∏ i ∈ I, f i).totalDegree ≤ I.card*d :=
  (totalDegree_finsetProd I f).trans (by simpa using sum_le_sum h)

def test (I : Finset ι) (n : ℕ) (f : ι → MvPolynomial σ ℂ) (v : ι → ℕ) :=
  ∏ i ∈ I, ∏ j ∈ (range (n+1)).erase (v i), (f i - C (j:ℂ))

lemma test_degree (I : Finset ι) (n : ℕ) (f : ι → MvPolynomial σ ℂ) (v : ι → ℕ)
    (h : ∀ i, (f i).totalDegree ≤ d) :
    (test I n f v).totalDegree ≤ I.card*((n+1)*d) := by
  refine prod_degree fun i _ => le_trans (prod_degree (d:=d) fun j _ => ?_) ?_
  · exact (totalDegree_sub_C_le _ _).trans (h i)
  · exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq (card_range _))

lemma test_eval {I : Finset ι} {f : ι → MvPolynomial σ ℂ} {x : σ → ℂ}
    {u : ι → ℕ} (hu : ∀ i, u i ≤ n) (he : ∀ i, eval x (f i) = (u i : ℂ))
    (v : ι → ℕ) :
    eval x (test I n f v) ≠ 0 ↔ ∀ i ∈ I, u i = v i := by
  simp only [test,map_prod,map_sub,he,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero,
    mem_erase,mem_range]
  constructor
  · intro h i hi
    by_contra hne
    exact h i hi _ ⟨hne,Nat.lt_succ_of_le (hu i)⟩ rfl
  · intro h i hi j hj h'
    exact hj.1 ((Nat.cast_injective (R:=ℂ) h').symm.trans (h i hi))

end Rigidity
end Patterns
