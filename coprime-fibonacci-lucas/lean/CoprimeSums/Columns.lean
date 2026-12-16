module

public import CoprimeSums.Exclude

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F]

/-- The coefficient at degree i, from 1 through q, is indexed by i modulo q. -/
def block (α : F) (q n : ℕ) (c : ℕ → F) : F :=
  (∑ i ∈ Icc 1 q, c (i % q) * α⁻¹^(n*i)) / (1-α⁻¹^(n*q))

def lambert (σ : F →+* ℂ) (α : F) (S : Set ℕ) (q : ℕ) (c : ℕ → ℕ → F) (n : ℕ) : ℂ :=
  if n ∈ S then σ (block α q n (c n)) else 0

def used (S : Set ℕ) (q : ℕ) (c : ℕ → ℕ → F) : Set ℕ :=
  {n ∈ S | ∃ i < q, c n i ≠ 0}

namespace Table
variable {σ : F →+* ℂ} {α : F} {S : Set ℕ} {q : ℕ} {c : ℕ → ℕ → F}

def entry (σ : F →+* ℂ) (α : F) (S : Set ℕ) (q : ℕ) (c : ℕ → ℕ → F) (k n : ℕ) : ℂ :=
  if n ∈ divs S k then σ (c n (k/n%q))*(σ α)⁻¹^k else 0

theorem absolute (h : Base σ α) (hq : 0 < q) (hc : (Set.range c).Finite) (S : Set ℕ) :
    Summable (Function.uncurry (entry σ α S q c)) := by
  let := hc.fintype
  obtain ⟨B,hB⟩ := Finite.bddAbove_range
    (fun t : ↥(Set.range c) × Fin q => ‖σ (t.1.val t.2)‖)
  have hd (k n : ℕ) (hn : n ∉ divs S k) : ‖entry σ α S q c k n‖ = 0 := by simp [entry,hn]
  apply summable_norm_iff.mp
  refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun k =>
    summable_of_ne_finset_zero (hd k),?_⟩
  have hu := (summable_pow_mul_geometric_of_norm_lt_one 1
    (r := ‖(σ α)⁻¹‖) (by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h.inv)).mul_left |B|
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) ?_ hu
  intro k
  change (∑' n, ‖entry σ α S q c k n‖) ≤ |B| * ((k:ℝ)^1 * ‖(σ α)⁻¹‖^k)
  rw [tsum_eq_sum (hd k),pow_one]
  calc
    _ ≤ ∑ _n ∈ divs S k, |B| * ‖(σ α)⁻¹‖^k := by
      refine sum_le_sum fun n hn => ?_
      rw [entry,ite_eq_left hn,norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right ((show ‖σ (c n (k/n%q))‖ ≤ B from
        hB ⟨(⟨c n,n,rfl⟩,⟨_,Nat.mod_lt (k/n) hq⟩),rfl⟩).trans (le_abs_self _)) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm |B|]
      have hle : #(divs S k) ≤ k := (card_filter_le _ _).trans (by simp)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)

theorem column (σ : F →+* ℂ) (α : F) (S : Set ℕ) (q : ℕ) (c : ℕ → ℕ → F) (k : ℕ) :
    (∑' n, entry σ α S q c k n) =
      σ (∑ n ∈ divs S k, c n (k/n%q)) * (σ α)⁻¹^k := by
  rw [tsum_eq_sum (s := divs S k) (fun n hn => by simp [entry,hn]),map_sum,sum_mul]
  exact sum_congr rfl fun n hn => ite_eq_left hn

end Table
end CoprimeSums
