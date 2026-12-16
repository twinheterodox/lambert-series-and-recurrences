module

public import CoprimeSums.Generated

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ} {q : ℕ}

/-- Contributions indexed by the divisor and its multiple. -/
def pieces (σ : F →+* ℂ) (α : F) (S : Set ℕ) (a : ℕ → ℕ → F) (k : ℕ) :=
  σ (∑ n ∈ divs S k, a n (k/n)) * (σ α)⁻¹^k

theorem linear_test [NumberField F] (h : Base σ α) (hq : 0 < q)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite)
    (D : Finset ℕ) (a : ℕ → ℕ → ℕ → F) (weight : ℕ → F) (z : ℕ → ℂ)
    (hz : ∀ d ∈ D, HasSum (pieces σ α S (a d)) (z d))
    (c : ℕ → ℕ → F) (hc : (Set.range c).Finite)
    (he : ∀ n ∈ S, ∀ i : ℕ, c n (i%q) = ∑ d ∈ D, weight d * a d n i)
    (ha : ∀ n ∈ S, ∃ i < q, c n i ≠ 0)
    (hv : (∑ d ∈ D, σ (weight d) * z d) ∈ Set.range σ) : False := by
  have hsum := hasSum_sum (f := fun d k => σ (weight d) * pieces σ α S (a d) k)
    (a := fun d => σ (weight d) * z d) (s := D) (fun d hd => (hz d hd).mul_left _)
  have hval : (∑' n, lambert σ α S q c n) = ∑ d ∈ D, σ (weight d) * z d := by
    apply (Table.change_order h hq hc hp).2.unique
    refine hsum.congr_fun fun k => ?_
    have hk : (∑ n ∈ divs S k, c n (k/n%q)) =
        ∑ n ∈ divs S k, ∑ d ∈ D, weight d * a d n (k/n) :=
      sum_congr rfl fun n hn => he n (mem_filter.mp hn).2.1 _
    rw [hk,sum_comm,map_sum,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum,map_mul,pieces,mul_assoc]
  exact hi (((periodic h hq hc hp hs).2.mp (hval ▸ hv)).subset (fun n hn => ⟨hn,ha n hn⟩))

theorem independent_of_test (D : Finset ℕ) (z : ℕ → ℂ) (r : F) (a : ℕ → F)
    (h : (∃ d ∈ D, a d ≠ 0) → (∑ d ∈ D, σ (a d)*z d) ∉ Set.range σ)
    (he : σ r + ∑ d ∈ D, σ (a d)*z d = 0) : r = 0 ∧ ∀ d ∈ D, a d = 0 := by
  have ha (d : ℕ) (hd : d ∈ D) : a d = 0 := by
    by_contra hh
    exact h ⟨d,hd,hh⟩ ⟨-r,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right he).symm⟩
  have hz : (∑ d ∈ D, σ (a d)*z d) = 0 :=
    sum_eq_zero fun d hd => by rw [ha d hd,map_zero,zero_mul]
  rw [hz,add_zero] at he
  exact ⟨σ.injective (he.trans (map_zero _).symm),ha⟩
end CoprimeSums
