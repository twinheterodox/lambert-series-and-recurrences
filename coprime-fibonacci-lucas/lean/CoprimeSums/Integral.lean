module

public import CoprimeSums.Place

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Tail
open NumberField
open scoped Classical nonZeroDivisors

variable {ι F : Type} [Field F] [NumberField F] [Fintype ι] {q : ℕ}
    {S : Set ℕ} {color : ℕ → ι} {f : ι → ℕ → F} {α y : F}

theorem clear (f : ι → ℕ → F) (q : ℕ) (y : F) :
    ∃ z : F, z ≠ 0 ∧ IsIntegral ℤ (z*y) ∧
      ∀ i k, k < q → IsIntegral ℤ (z*f i k) := by
  let s := insert y ((univ ×ˢ range q).image fun t : ι × ℕ => f t.1 t.2)
  obtain ⟨z,hz⟩ := IsLocalization.exist_integer_multiples (𝓞 F)⁰ s (id : F → F)
  refine ⟨algebraMap (𝓞 F) F z.val,RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero z.property),?_⟩
  have aux (x : F) (hx : x ∈ s) : IsIntegral ℤ (algebraMap (𝓞 F) F z.val * x) := by
    obtain ⟨b,hb⟩ := hz x hx
    rw [Algebra.smul_def,id] at hb
    rw [←hb]
    exact b.property
  exact ⟨aux y (mem_insert_self ..),fun i k hk => aux _ (mem_insert_of_mem (mem_image.mpr
    ⟨(i,k),mem_product.mpr ⟨mem_univ _,mem_range.mpr hk⟩,rfl⟩))⟩

theorem uniform (f : ι → ℕ → F) (q : ℕ) (y : F) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ σ : F →+* ℂ, ‖σ y‖ ≤ B) ∧
      ∀ (σ : F →+* ℂ) i k, k < q → ‖σ (f i k)‖ ≤ B := by
  obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun t : (F →+* ℂ) × ι × Fin q =>
    ‖t.1 (f t.2.1 t.2.2)‖)
  obtain ⟨c,hc⟩ := Finite.bddAbove_range (fun σ : F →+* ℂ => ‖σ y‖)
  exact ⟨max 0 (max c b),le_max_left ..,fun σ => le_max_of_le_right
    (le_max_of_le_left (hc ⟨σ,rfl⟩)), fun σ i k hk => le_max_of_le_right
      (le_max_of_le_right (hb ⟨(σ,i,⟨k,hk⟩),rfl⟩))⟩

def residues (α y : F) (b : ℕ → F) : ℕ → F
  | 0 => y
  | n+1 => α * residues α y b n - b (n+1)

omit [NumberField F] [Fintype ι] in
theorem integral (ha : IsIntegral ℤ α) (hy : IsIntegral ℤ y) (hq : 0 < q)
    (hf : ∀ i k, k < q → IsIntegral ℤ (f i k)) (n : ℕ) :
    IsIntegral ℤ (residues α y (digit S q color f) n) := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [residues]
    exact (ha.mul ih).sub (IsIntegral.sum _ fun _ _ => hf _ _ (Nat.mod_lt _ hq))

theorem empty (hi : S.Infinite) (hp : ∀ n ∈ S, 1 < n)
    (hc : S.Pairwise Nat.Coprime) (hq : 0 < q) (hα : α ≠ 0) (ha : IsIntegral ℤ α)
    (hy : IsIntegral ℤ y) (hf : ∀ i k, k < q → IsIntegral ℤ (f i k))
    (hu : ∀ n ∈ S, ∃ r ∈ Icc 1 q, f (color n) (r%q) ≠ 0)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (he : ∀ σ : F →+* ℂ, (Series σ α (digit S q color f) y ∧ ‖(σ α)⁻¹‖ ≤ x) ∨ ‖σ α‖ ≤ x) :
    False := by
  obtain ⟨B,hB,h0,h1⟩ := uniform f q y
  obtain ⟨R,hR,hg⟩ := tame hx hx1
  let T := residues α y (digit S q color f)
  have hr : Recur α (digit S q color f) T := fun n => by simp only [T,residues]
  let U := B + B * (∑' j, scale R j*x^j)
  let M := ⌈U⌉₊
  refine World.no_small hi hp hc hq hR color f hu hα hr (Mesh.allot F M) ?_
  intro w hw hle
  subst S
  refine ⟨Mesh.ball F (M*w.H^3),by rw [w.Hm]; exact Mesh.compressed F w.m M,?_⟩
  intro N tag hs ht d hd
  have aux (u : Bool) : T (N/d+w.shift (d,u,false)) ∈ Mesh.ball F (M*w.H^3) := by
    refine (Mesh.mem F).mpr ⟨integral ha hy hq hf _,?_⟩
    intro σ
    refine (World.endpoints hs ht hR hle hd hB hx hx1 (fun n k => h1 σ (color n) _ (Nat.mod_lt k hq))
      hα (h0 σ) hr hg (he σ) u).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil U) (by positivity)
  exact ⟨by simpa [World.shift] using aux false,by simpa [World.shift] using aux true⟩

end Tail
end CoprimeSums
