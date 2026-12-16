module

public import CoprimeSums.Joint

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

def selected (S : Set ℕ) (p : ℕ → Bool) (n : ℕ) : ℝ :=
  if n ∈ S then (if p n then (n.fib:ℝ)⁻¹ else (lucas n:ℝ)⁻¹) else 0

def flag (b : Bool) : ℝ := if b then 1 else 0

theorem flag_in (b : Bool) : flag b ∈ K := by
  cases b
  · exact K.zero_mem
  · exact K.one_mem

theorem choice_sum {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (p : ℕ → Bool) :
    Summable (selected S p) := by
  have hf : family (fun n => flag (p n)) (fun n => flag (!p n)) := by
    refine ⟨fun n => ⟨flag_in _,flag_in _⟩,?_⟩
    exact (Set.finite_range (fun b => (flag b,flag (!b)))).subset
      (by rintro _ ⟨n,rfl⟩; exact ⟨p n,rfl⟩)
  refine (weighted_criterion hs hf).1.congr ?_
  intro n
  cases h : p n <;> simp [weighted,term,selected,flag,h]

theorem choices {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (p t : ℕ → Bool) :
    ((∑' n, selected S p n) - (∑' n, selected S t n)) ∈ K ↔
      {n ∈ S | p n ≠ t n}.Finite := by
  let u (n : ℕ) := flag (p n) - flag (t n)
  have hf : family u (fun n => -u n) := by
    have h (n : ℕ) : u n ∈ K := K.sub_mem (flag_in _) (flag_in _)
    refine ⟨fun n => ⟨h n,K.neg_mem (h n)⟩,?_⟩
    refine (Set.finite_range (fun b : Bool × Bool =>
      (flag b.1-flag b.2,-(flag b.1-flag b.2)))).subset ?_
    rintro _ ⟨n,rfl⟩
    exact ⟨(p n,t n),rfl⟩
  have he : (fun n => selected S p n - selected S t n) = weighted S u (fun n => -u n) := by
    funext n
    by_cases hn : n ∈ S
    · cases h1 : p n <;> cases h2 : t n <;> simp [selected,weighted,term,hn,u,flag,h1,h2,div_eq_mul_inv] <;> ring
    · simp [selected,weighted,hn]
  have hh : active S u (fun n => -u n) = {n ∈ S | p n ≠ t n} := by
    ext n
    cases h1 : p n <;> cases h2 : t n <;> simp [active,u,flag,h1,h2]
  rw [← (choice_sum hs p).tsum_sub (choice_sum hs t),he,(weighted_criterion hs hf).2,hh]
end CoprimeSums
