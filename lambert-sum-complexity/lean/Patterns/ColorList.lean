module
public import Patterns.Patterns

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open Scales Signal Prism E257 Real
open scoped Classical
variable {A : Set ℕ} {b a h : ℕ} {C : Type*}

def record (col : ℕ → C) (n : ℕ) : List (C × ℕ) :=
  (n.primeFactors.sort (· ≤ ·)).map (fun q => (col q,n.factorization q))

theorem append_record (col : ℕ → C) (ha : 0 < a) (p : Fin h ↪o ℕ)
    (hp : ∀ i, (p i).Prime ∧ a < p i) (u : Finset (Fin h)) :
    record col (a*(∏ i ∈ u, p i)) = record col a ++
      (u.sort (· ≤ ·)).map (fun i => (col (p i),1)) := by
  let n := ∏ i ∈ u, p i
  have hv : Layer.avail (a:ℝ) ∅ (u.image p) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact ⟨(hp i).1,by exact_mod_cast (hp i).2,by simp⟩
  have hn : n = ∏ q ∈ u.image p, q := by rw [prod_image p.injective.injOn]
  have hn0 : 0 < n := hn.symm ▸ hv.prod_pos
  have hnf : n.primeFactors = u.image p := hn.symm ▸ hv.factors
  have hns : Squarefree n := hn.symm ▸ hv.sqfree
  have hs : ((a*n).primeFactors.sort (· ≤ ·)) =
      a.primeFactors.sort (· ≤ ·) ++ (u.sort (· ≤ ·)).map p := by
    apply (sortedLT_sort _).eq_of_mem_iff
    · rw [List.sortedLT_iff_pairwise,List.pairwise_append,List.pairwise_map]
      refine ⟨(sortedLT_sort _).pairwise,(sortedLT_sort _).pairwise.imp
        (fun h => p.strictMono h),?_⟩
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact (Nat.le_of_mem_primeFactors (show x ∈ a.primeFactors by simpa using hx)).trans_lt (hp i).2
    · intro x
      simp [Nat.primeFactors_mul ha.ne' hn0.ne',hnf]
  change record col (a*n) = _
  unfold record
  rw [hs,List.map_append,List.map_map,Nat.factorization_mul ha.ne' hn0.ne']
  congr 1
  · apply List.map_congr_left
    intro q hq
    have hnq : q ∉ n.primeFactors := by
      rw [hnf]
      intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hp i).2.not_ge (Nat.le_of_mem_primeFactors (show p i ∈ a.primeFactors by simpa using hq))
    have hzero : n.factorization q = 0 := Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact hnq)
    simp [hzero]
  · apply List.map_congr_left
    intro i hi
    have hai : a.factorization (p i) = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hd => (hp i).2.not_ge (Nat.le_of_dvd ha hd))
    have hni : n.factorization (p i) ≠ 0 := Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization,hnf]
      exact mem_image_of_mem _ (show i ∈ u by simpa using hi))
    have ht : n.factorization (p i) = 1 := by have := hns.natFactorization_le_one (p i); omega
    simp [hai,ht]

end Patterns
