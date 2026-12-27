module
public import Patterns.Rank

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}
variable [Fintype ι] [Fintype τ]
variable {U V R L P Q : Finset ℕ}
variable {A : Set ℕ}

def keep (P U : Finset ℕ) : ℂ := if Disjoint P U then 1 else 0

lemma keep_union (P U V : Finset ℕ) : keep P (U ∪ V) = keep P U * keep P V := by
  simp only [keep,disjoint_union_right]
  split_ifs <;> simp_all

def project (u : ι → Finset ℕ) (v : τ → Finset ℕ) (M : Matrix ι τ ℂ) (P : Finset ℕ) : ℂ :=
  ∑ i, ∑ j, keep P (u i ∪ v j) * M i j

def edits (T M : Matrix ι τ ℂ) :=
  univ.filter (fun x : ι × τ => T x.1 x.2 ≠ M x.1 x.2)

def Resistant (T : Matrix ι τ ℂ) (m n : ℕ) : Prop :=
  ∀ M : Matrix ι τ ℂ, (edits T M).card ≤ m → n < M.rank

lemma corrections (u : ι → Finset ℕ) (v : τ → Finset ℕ)
    (T M : Matrix ι τ ℂ) (h : (edits T M).card ≤ m) :
    ∃ w : Fin m → Finset ℕ × ℂ, ∀ P, project u v T P =
      project u v M P + ∑ j, keep P (w j).1 * (w j).2 := by
  let f (x : ι × τ) := (u x.1 ∪ v x.2,T x.1 x.2 - M x.1 x.2)
  obtain ⟨w,hw⟩ := pad ((Fintype.card_coe _).trans_le h)
    (fun x : ↥(edits T M) => f x.val) (∅,0)
  refine ⟨w,fun P => ?_⟩
  have he := hw (fun x => keep P x.1*x.2) (by simp)
  rw [← he,← sub_eq_iff_eq_add',project,project,← sum_sub_distrib]
  have aux (i : ι) : (∑ j, keep P (u i ∪ v j)*T i j) - (∑ j, keep P (u i ∪ v j)*M i j) =
      ∑ j, keep P (f (i,j)).1 * (f (i,j)).2 := by
    simp [f,mul_sub,sum_sub_distrib]
  simp_rw [aux]
  rw [← Fintype.sum_prod_type (fun x => keep P (f x).1 * (f x).2),
    ← sum_subtype (edits T M) (fun _ => Iff.rfl) (fun x => keep P (f x).1 * (f x).2)]
  symm
  apply sum_subset (subset_univ _)
  intro x hx he'
  have heq : T x.1 x.2 = M x.1 x.2 := by simpa [edits] using he'
  simp [f,heq]

lemma projected (u : ι → Finset ℕ) (v : τ → Finset ℕ)
    (M : Matrix ι τ ℂ) (h : M.rank ≤ n) :
    ∃ f g : Fin n → Finset ℕ → ℂ, ∀ P Q R, (∀ i, keep P (u i) = keep Q (u i)) →
      (∀ j, keep P (v j) = keep R (v j)) →
      project u v M P = ∑ j, f j Q * g j R := by
  obtain ⟨x,y,hx⟩ := factors M h
  refine ⟨fun z Q => ∑ i, keep Q (u i) * x z i,
    fun z R => ∑ j, keep R (v j) * y z j, fun P Q R hq hr => ?_⟩
  unfold project
  simp_rw [hx, keep_union, hq, hr, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro j _
  ring

end Rigidity

end Patterns
