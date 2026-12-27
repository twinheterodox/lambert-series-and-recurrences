module
public import Patterns.Representation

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

lemma by_size (hu : U.card ≤ k) (f : Finset ℕ → ℂ) :
    ∑ S ∈ U.powerset, f S = ∑ r : Fin (k+1), ∑ S : Slice U r, f S.val := by
  rw [sum_powerset]
  have he (r : Fin (k+1)) : (∑ S : Slice U r, f S.val) = ∑ S ∈ U.powersetCard r, f S :=
    (sum_subtype _ (fun _ => Iff.rfl) f).symm
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun r => ∑ S ∈ U.powersetCard r, f S)]
  apply sum_subset (range_mono (Nat.succ_le_succ hu))
  intro r _ hr
  rw [powersetCard_eq_empty.mpr (by simp only [mem_range] at hr; omega),sum_empty]

lemma decompose (hu : U.card ≤ k) (hv : V.card ≤ k) (A : Set ℕ) (a : ℕ) (P : Finset ℕ) :
    (∑ S ∈ U.powerset, ∑ T ∈ V.powerset, keep P (S ∪ T)*entry A a S T) =
      ∑ r : Fin (k+1), ∑ t : Fin (k+1), reading A a U V r t P := by
  rw [by_size hu]
  apply sum_congr rfl
  intro r _
  simp_rw [by_size hv]
  rw [sum_comm]
  rfl

lemma union_sum (h : Disjoint U V) (f : Finset ℕ → ℂ) :
    (∑ W ∈ (U ∪ V).powerset, f W) =
      ∑ S ∈ U.powerset, ∑ T ∈ V.powerset, f (S ∪ T) := by
  rw [← sum_product' _ _ (fun S T => f (S ∪ T))]
  apply sum_bij' (fun W _ => (W ∩ U,W ∩ V)) (fun ST _ => ST.1 ∪ ST.2)
  · exact fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro ST hs
    obtain ⟨h1,h2⟩ := mem_product.mp hs
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp h1) (mem_powerset.mp h2))
  · intro W hw
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hw)]
  · rintro ⟨S,T⟩ hs
    have hs' : S ⊆ U := mem_powerset.mp (mem_product.mp hs).1
    have ht' : T ⊆ V := mem_powerset.mp (mem_product.mp hs).2
    have h₁ : Disjoint T U := (h.mono_right ht').symm
    have h₂ : Disjoint S V := h.mono_left hs'
    change ((S ∪ T) ∩ U,(S ∪ T) ∩ V) = (S,T)
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr hs',
      inter_eq_left.mpr ht',disjoint_iff_inter_eq_empty.mp h₁,
      disjoint_iff_inter_eq_empty.mp h₂,union_empty,empty_union]
  · intro W hw
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hw)]

lemma avoid_sum (P U : Finset ℕ) (f : Finset ℕ → ℂ) :
    ∑ W ∈ (U \ P).powerset, f W = ∑ W ∈ U.powerset, keep P W * f W := by
  have he : (U \ P).powerset = U.powerset.filter (Disjoint P) := by
    ext W
    simp only [mem_powerset,mem_filter,subset_sdiff,disjoint_comm (a:=P)]
  rw [he,sum_filter]
  simp [keep,ite_mul]

end Rigidity

end Patterns
