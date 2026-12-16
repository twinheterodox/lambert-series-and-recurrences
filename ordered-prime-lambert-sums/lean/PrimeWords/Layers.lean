module

public import PrimeWords.Atoms

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type}
open scoped Classical

def layer (χ : ℕ → Option α) (x : List α) (m : ℕ) :=
  Squarefree m ∧ reads χ x m.primeFactors

def layerWeight (χ : ℕ → Option α) (x : List α) (m : ℕ) : ℤ :=
  if layer χ x m then 1 else 0

theorem split_count (p : ℕ) (S : Finset ℕ) (hn : p ∉ S) (P : Finset ℕ → Prop)
    [DecidablePred P] :
    #((insert p S).powerset.filter P) = #(S.powerset.filter P) +
      #(S.powerset.filter fun U => P (insert p U)) := by
  have avoid (U) (hu : U ∈ S.powerset) : p ∉ U := fun hp => hn (mem_powerset.mp hu hp)
  have dj : Disjoint S.powerset (S.powerset.image (insert p)) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    exact avoid _ hu (mem_insert_self ..)
  rw [powerset_insert,filter_union,card_union_of_disjoint
    (dj.mono (filter_subset ..) (filter_subset ..)),filter_image,card_image_of_injOn]
  intro U hu V hv hh
  have hm := avoid _ (mem_filter.mp hu).1
  have hn' := avoid _ (mem_filter.mp hv).1
  simpa [hm,hn'] using congrArg (fun t : Finset ℕ => t.erase p) hh

theorem read_count [DecidableEq α] (χ : ℕ → Option α) (S : Finset ℕ) (x : List α) :
    #(S.powerset.filter (reads χ x)) = hits (word χ S) x := by
  induction S using Finset.induction_on_min generalizing x with
  | empty => cases x <;> simp [filter_singleton,reads,word,hits]
  | insert p S hp ih =>
    have hn : p ∉ S := fun hm => (hp p hm).false
    have hs := sort_insert (· ≤ ·) (fun q hq => (hp q hq).le) hn
    have he : (S.powerset.filter fun U => reads χ x (insert p U)) =
        S.powerset.filter (fun U => χ p :: (U.sort (· ≤ ·)).map χ = x.map some) := by
      apply filter_congr
      intro U hu
      have ht := mem_powerset.mp hu
      rw [reads,sort_insert _ (fun q hq => (hp q (ht hq)).le) (fun hm => hn (ht hm)),
          List.map_cons]
    rw [split_count _ _ hn,ih,he]
    unfold word
    rw [hs,List.filterMap_cons]
    cases χ p with
    | none => cases x <;> simp [hits]
    | some a =>
      cases x with
      | nil => simp [hits]
      | cons b y =>
        by_cases hab : a=b
        · simp [hab,hits,← show ∀ U : Finset ℕ, reads χ y U =
            ((U.sort (· ≤ ·)).map χ = y.map some) from fun _ => rfl,ih,word]
        · simp [hab,hits]

theorem layer_digits [DecidableEq α] (χ : ℕ → Option α) (x : List α)
    {n : ℕ} (hn : n ≠ 0) :
    contribution (layerWeight χ x) n = (hits (word χ n.primeFactors) x:ℤ) := by
  have he : #(n.divisors.filter (layer χ x)) = #(n.primeFactors.powerset.filter (reads χ x)) := by
    have hf : ∀ S ∈ n.primeFactors.powerset, (∏ p ∈ S, p).primeFactors = S :=
      fun _ h => Nat.primeFactors_prod fun _ hp =>
        Nat.prime_of_mem_primeFactors (mem_powerset.mp h hp)
    refine card_bij' (fun m _ => m.primeFactors) (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hd,_,hc⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hn),hc⟩
    · intro S hs
      obtain ⟨h,c⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,?_,by rw [hf S h];exact c⟩
      · exact (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp h)).trans (Nat.prod_primeFactors_dvd _)
      have hh := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
      rwa [hf S h] at hh
    · exact fun _ hm => Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.1
    exact fun _ hs => hf _ (mem_filter.mp hs).1
  rw [← read_count,← he]
  simp [contribution,layerWeight]

end PrimeWords
