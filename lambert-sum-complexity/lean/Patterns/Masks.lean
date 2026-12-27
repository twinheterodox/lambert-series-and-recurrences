module
public import Patterns.Projection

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

def low (H : ℕ) (P : Finset ℕ) := P.filter (· ≤ H)
def high (H : ℕ) (P : Finset ℕ) := P.filter (H < ·)

lemma partition (H : ℕ) (P : Finset ℕ) : low H P ∪ high H P = P := by
  ext i; simp only [low,high,mem_union,mem_filter]; grind
lemma apart (H : ℕ) (P : Finset ℕ) : Disjoint (low H P) (high H P) :=
  disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2.not_ge (mem_filter.mp h).2
lemma low_sub (H : ℕ) (P : Finset ℕ) : low H P ⊆ P := filter_subset _ _
lemma high_sub (H : ℕ) (P : Finset ℕ) : high H P ⊆ P := filter_subset _ _

lemma reduce_keep {P U W : Finset ℕ} (hu : U ⊆ W) :
    keep P U = keep (P ∩ W) U := by
  have h : Disjoint P U ↔ Disjoint (P ∩ W) U :=
    ⟨fun h => h.mono_left inter_subset_left,fun h => disjoint_left.mpr fun _ he ht =>
      disjoint_left.mp h (mem_inter.mpr ⟨he,hu ht⟩) ht⟩
  simp [keep,h]

lemma labels_sub (p : ι → Finset ℕ) (i : ι) : p i ⊆ labels p :=
  subset_biUnion_of_mem _ (mem_univ i)

def bit (U : Finset ℕ) (q : ℕ) : ℂ := if q ∈ U then 0 else 1

lemma mask (p : ι → Finset ℕ) (i : ι) (U : Finset ℕ) :
    (∏ q : ↥(labels p), if q.val ∈ p i then bit U q.val else 1) = keep (p i) U := by
  unfold keep
  split
  next h =>
    apply prod_eq_one
    intro q _
    by_cases he : q.val ∈ p i
    · simp [he,bit,disjoint_left.mp h he]
    · simp [he]
  next h =>
    obtain ⟨q,hq,hu⟩ := not_disjoint_iff.mp h
    apply prod_eq_zero (mem_univ (⟨q,labels_sub p i hq⟩ : ↥(labels p)))
    simp [hq,bit,hu]

def leftSet (p : ι → Finset ℕ) (H : ℕ) := univ.image (fun i => low H (p i))
def rightSet (p : ι → Finset ℕ) (H : ℕ) := univ.image (fun i => high H (p i))
abbrev fields (p : ι → Finset ℕ) (H m n : ℕ) :=
  (Fin n × (↥(leftSet p H) ⊕ ↥(rightSet p H))) ⊕ (Fin m × Option ↥(labels p))

def formula (p : ι → Finset ℕ) (H m n : ℕ) (tag : fields p H m n → σ) (i : ι) :
    MvPolynomial σ ℂ :=
  (∑ j : Fin n, X (tag (.inl (j,.inl ⟨low H (p i),mem_image_of_mem _ (mem_univ i)⟩))) *
    X (tag (.inl (j,.inr ⟨high H (p i),mem_image_of_mem _ (mem_univ i)⟩)))) +
  ∑ j : Fin m, (∏ q : ↥(labels p), if q.val ∈ p i then
    X (tag (.inr (j,some q))) else 1) * X (tag (.inr (j,none)))

theorem formula_degree (hl : (labels p).card ≤ k) (H m n : ℕ)
    (tag : fields p H m n → σ) (i : ι) :
    (formula p H m n tag i).totalDegree ≤ k+2 := by
  refine (totalDegree_add _ _).trans (max_le (sum_degree fun j _ => ?_) (sum_degree fun j _ => ?_))
  · exact (totalDegree_mul _ _).trans (by simp)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add
      (le_trans (prod_degree (d:=1) fun q _ => ?_) (by simpa using hl))
      (by simp))
    split <;> simp

end Rigidity

end Patterns
