module

public import CoprimeSums.Switch

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

variable {I : Type} {S : Set ℕ}

def overlap (D : Finset I) (T : I → Set ℕ) (n : ℕ) :=
  D.filter fun i => n ∈ T i

theorem totals (D : Finset I) (T : I → Set ℕ) (u v : I → ℝ)
    (hu : ∀ i ∈ D, u i ∈ K) (hv : ∀ i ∈ D, v i ∈ K) :
    family (fun n => ∑ i ∈ overlap D T n, u i) (fun n => ∑ i ∈ overlap D T n, v i) := by
  constructor
  · intro n
    exact ⟨K.sum_mem fun i hi => hu i (mem_filter.mp hi).1,
      K.sum_mem fun i hi => hv i (mem_filter.mp hi).1⟩
  refine (D.powerset.finite_toSet.image (fun t => (∑ i ∈ t, u i, ∑ i ∈ t, v i))).subset ?_
  rintro _ ⟨n,rfl⟩
  exact ⟨_,mem_powerset.mpr (filter_subset _ _),rfl⟩

theorem simultaneous (hs : S.Pairwise Nat.Coprime) (D : Finset I) (T : I → Set ℕ)
    (hsub : ∀ i ∈ D, T i ⊆ S) (hi : ∀ i ∈ D, (T i).Infinite)
    (hp : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (T i ∩ T j).Finite)
    (r : ℝ) (u v : I → ℝ) (hr : r ∈ K) (hu : ∀ i ∈ D, u i ∈ K) (hv : ∀ i ∈ D, v i ∈ K)
    (he : r + ∑ i ∈ D, (u i * (∑' n : ℕ, if n ∈ T i then (n.fib:ℝ)⁻¹ else 0) +
      v i * (∑' n : ℕ, if n ∈ T i then (lucas n:ℝ)⁻¹ else 0)) = 0) :
    r = 0 ∧ ∀ i ∈ D, u i = 0 ∧ v i = 0 := by
  let z (i : I) := u i * (∑' n, selected (T i) (fun _ => true) n) +
    v i * (∑' n, selected (T i) (fun _ => false) n)
  have he' : r + ∑ i ∈ D, z i = 0 := he
  let A (n : ℕ) := ∑ i ∈ overlap D T n, u i
  let B (n : ℕ) := ∑ i ∈ overlap D T n, v i
  have ht (i : I) (h : i ∈ D) : HasSum (weighted (T i) (fun _ => u i) (fun _ => v i)) (z i) := by
    have hti := hs.mono (hsub i h)
    refine (((choice_sum hti (fun _ => true)).hasSum.mul_left (u i)).add
      ((choice_sum hti (fun _ => false)).hasSum.mul_left (v i))).congr_fun ?_
    intro n
    by_cases hn : n ∈ T i <;> simp [weighted,term,selected,hn,div_eq_mul_inv]
  have hz : HasSum (weighted S A B) (∑ i ∈ D, z i) := by
    refine (hasSum_sum (s := D) (f := fun i => weighted (T i) (fun _ => u i) (fun _ => v i)) ht).congr_fun ?_
    intro n
    by_cases hn : n ∈ S
    · rw [weighted,ite_eq_left hn,term]
      unfold A B overlap
      rw [sum_div,sum_div,←sum_add_distrib,sum_filter]
      rfl
    · rw [weighted,ite_eq_right hn]
      exact (sum_eq_zero (fun i h => ite_eq_right (fun h' => hn (hsub i h h')))).symm
  have hfin : (active S A B).Finite := (weighted_criterion hs (totals D T u v hu hv)).2.mp
    (by rw [hz.tsum_eq,eq_neg_of_add_eq_zero_right he']; exact K.neg_mem hr)
  have hv' (i : I) (h : i ∈ D) : u i = 0 ∧ v i = 0 := by
    let E := ⋃ j ∈ (↑(D.erase i) : Set I), T i ∩ T j
    have hf : E.Finite := (D.erase i).finite_toSet.biUnion fun j hj =>
      hp i h j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    obtain ⟨n,hn,hn'⟩ := ((hi i h).sdiff (hf.union hfin)).nonempty
    have ho : overlap D T n = {i} := by
      ext j
      rw [overlap,mem_filter,mem_singleton]
      refine ⟨fun hj => ?_,by rintro rfl; exact ⟨h,hn⟩⟩
      by_contra hne
      exact hn' (.inl (Set.mem_biUnion (mem_erase.mpr ⟨hne,hj.1⟩) ⟨hn,hj.2⟩))
    have heq : A n = 0 ∧ B n = 0 := by
      by_contra hne
      exact hn' (.inr ⟨hsub i h hn,not_and_or.mp hne⟩)
    simpa only [A,B,ho,sum_singleton] using heq
  refine ⟨?_,hv'⟩
  rw [sum_eq_zero (fun i hi => by simp [z,(hv' i hi).1,(hv' i hi).2]),add_zero] at he'
  exact he'
end CoprimeSums
