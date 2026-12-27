module
public import Patterns.Interpolation

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}

lemma pad {α : Type} [Fintype ι] (h : Fintype.card ι ≤ n) (f : ι → α) (z : α) :
    ∃ g : Fin n → α, ∀ w : α → ℂ, w z = 0 → ∑ i, w (f i) = ∑ j, w (g j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (h.trans_eq (Fintype.card_fin n).symm)
  let g (j : Fin n) := if hj : ∃ i, e i = j then f hj.choose else z
  refine ⟨g,fun w hw => Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)⟩
  · have hj' : ¬ ∃ i, e i = j := hj
    simp [g,hj',hw]
  · have hj : ∃ t, e t = e i := ⟨i,rfl⟩
    unfold g; rw [dite_eq_left hj,e.injective hj.choose_spec]

theorem factors [Fintype ι] [Fintype τ] (L : Matrix ι τ ℂ) (h : L.rank ≤ n) :
    ∃ u : Fin n → ι → ℂ, ∃ v : Fin n → τ → ℂ, ∀ i j, L i j = ∑ x, u x i * v x j := by
  let V := Submodule.span ℂ (Set.range L.col)
  let c (j : τ) : V := ⟨L.col j,Submodule.subset_span (Set.mem_range_self _)⟩
  let b := Module.finBasis ℂ V
  let w (x : Fin (Module.finrank ℂ V)) : (ι → ℂ) × (τ → ℂ) :=
    ⟨(b x).val,fun j => b.repr (c j) x⟩
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨g,hg⟩ := pad ((Fintype.card_fin _).trans_le h) w 0
  refine ⟨fun x => (g x).1,fun x => (g x).2,fun i j => ?_⟩
  refine Eq.trans ?_ (hg (fun a => a.1 i * a.2 j) (by simp))
  have hsum := congrArg (fun v : V => v.val i) (b.sum_repr (c j))
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul,mul_comm,w,c,Matrix.col_apply] using hsum.symm

end Rigidity

end Patterns
