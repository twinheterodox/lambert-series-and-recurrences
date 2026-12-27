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

/-- Count integral messages by interpolating on their coordinates before
pullback to the space of parameters. The parameters themselves are complex. -/
theorem polynomial_count [Fintype σ] (I : Finset ι) (G : Finset (ι → ℕ))
    (hi : ∀ v ∈ G, ∀ w ∈ G, (∀ i ∈ I, v i = w i) → v = w)
    (hn : ∀ v ∈ G, ∀ i, v i ≤ n) (f : ι → MvPolynomial σ ℂ)
    (hd : ∀ i, (f i).totalDegree ≤ d)
    (he : ∀ v ∈ G, ∃ x, ∀ i, eval x (f i) = (v i:ℂ)) :
    G.card ≤ (I.card*((n+1)*d)+1)^Fintype.card σ := by
  let N := I.card*((n+1)*d)
  let g (v : ↥G) : restrictDegree σ ℂ N :=
    ⟨test I n f v.val,restrictTotalDegree_le_restrictDegree σ ℂ N
      ((mem_restrictTotalDegree σ N _).mpr (test_degree I n f v.val hd))⟩
  have hg : LinearIndependent ℂ g := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc v
    obtain ⟨x,hx⟩ := he v.val v.property
    let L := (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] ℂ).toLinearMap.comp
      (restrictDegree σ ℂ N).subtype
    have ht (w : ↥G) : L (g w) ≠ 0 ↔ v = w := by
      change eval x (test I n f w.val) ≠ 0 ↔ _
      rw [test_eval (hn _ v.property) hx]
      exact ⟨fun h => Subtype.ext (hi _ v.property _ w.property h),by rintro rfl i _; rfl⟩
    have hz := congrArg L hc
    rw [map_sum,map_zero,sum_eq_single v] at hz
    · rw [map_smul,smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_right ((ht v).mpr rfl)
    · intro w _ hw
      rw [map_smul,not_ne_iff.mp (mt (ht w).mp (Ne.symm hw)),smul_zero]
    · simp
  exact (Fintype.card_coe G).symm.trans_le (hg.fintype_card_le_finrank.trans (dimension N))

end Rigidity

end Patterns
