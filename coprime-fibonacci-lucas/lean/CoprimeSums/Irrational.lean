module

public import CoprimeSums.Powers
public import CoprimeSums.Original

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

theorem rational_base : Base (Rat.castHom ℂ) 2 := by
  refine ⟨?_,by rw [map_ofNat,Complex.norm_ofNat]; norm_num,?_⟩
  · exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℚ) 2)
  · intro τ
    right; left
    exact Subsingleton.elim _ _

theorem at_two {S : Set ℕ} (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime)
    (hi : S.Infinite) : Irrational (∑' n : ℕ, if n ∈ S then ((2:ℝ)^n-1)⁻¹ else 0) := by
  rintro ⟨a,ha⟩
  have hx : lambertValue S 2 = (a : ℂ) := by
    rw [←Complex.ofReal_ratCast,ha,Complex.ofReal_tsum]
    unfold lambertValue
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ S <;> simp [hn]
  have hv := powers_independent rational_base hp hs hi {1}
    (by simp) (-a) (fun _ => 1) (by simp [hx])
  simpa using hv.2 1 (mem_singleton_self _)
end CoprimeSums
