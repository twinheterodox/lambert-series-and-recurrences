module

public import PrimeWords.Universal
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Range

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α ι : Type}

def word (χ : ℕ → Option α) (P : Finset ℕ) :=
  (P.sort (· ≤ ·)).filterMap χ

def reads (χ : ℕ → Option α) (x : List α) (S : Finset ℕ) :=
  (S.sort (· ≤ ·)).map χ = x.map some

def Before (P Q : Finset ℕ) := ∀ p ∈ P, ∀ q ∈ Q, p < q

variable {P Q : Finset ℕ} {χ : ℕ → Option α}

theorem word_join (χ : ℕ → Option α) (h : Before P Q) :
    word χ (P ∪ Q) = word χ P ++ word χ Q := by
  let l := P.sort (· ≤ ·) ++ Q.sort (· ≤ ·)
  have hs : l.Pairwise (· < ·) := by
    rw [show l = _ ++ _ from rfl,List.pairwise_append]
    exact ⟨P.sortedLT_sort.pairwise,Q.sortedLT_sort.pairwise,
      fun p hp q hq => h p (mem_sort _ |>.mp hp) q (mem_sort _ |>.mp hq)⟩
  have hi : P ∪ Q = l.toFinset := by simp [l]
  have hu : (P ∪ Q).sort (· ≤ ·) = l := by
    rw [hi]
    exact (List.toFinset_sort _ hs.nodup).mpr (hs.imp fun h => h.le)
  unfold word
  rw [hu,List.filterMap_append]

theorem word_length (χ : ℕ → Option α) (P : Finset ℕ) : (word χ P).length ≤ #P :=
  (List.length_filterMap_le _ _).trans (by simp)

theorem word_constant {c : α} (h : ∀ p ∈ P, χ p = some c) :
    word χ P = List.replicate #P c := by
  have e : word χ P = (P.sort (· ≤ ·)).filterMap (some ∘ (fun _ => c)) :=
    List.filterMap_congr fun x hx => h x ((mem_sort _).mp hx)
  rw [e,List.filterMap_eq_map]
  apply List.eq_replicate_iff.mpr
  simp

def Rich (χ : ℕ → Option α) := ∀ a, {p : ℕ | p.Prime ∧ χ p = some a}.Infinite

theorem Rich.batch (r : Rich χ) (ι : Type) [Fintype ι] (D : ℕ) (a : α) :
    ∃ g : ι → ℕ, Function.Injective g ∧ ∀ i, D < g i ∧ (g i).Prime ∧ χ (g i) = some a := by
  let S := {p : ℕ | p.Prime ∧ χ p = some a} \ Set.Iic D
  have hi : S.Infinite := (r a).sdiff (Set.finite_Iic D)
  let e := hi.natEmbedding S
  let f := Fintype.equivFin ι
  refine ⟨fun i => (e (f i).val).val,?_,?_⟩
  · exact fun i j h => f.injective (Fin.ext (e.injective (Subtype.ext h)))
  intro i
  have hh := (e (f i).val).property
  exact ⟨lt_of_not_ge hh.2,hh.1⟩

end PrimeWords
