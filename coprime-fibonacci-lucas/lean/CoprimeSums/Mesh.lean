module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Mesh
open NumberField
open scoped Classical

def cell (M : ℕ) (x : ℝ) : ℕ := ⌊4*(x+M)⌋₊

theorem cell_size {x : ℝ} {M : ℕ} (h : |x| ≤ M) : cell M x < 8*M+1 := by
  apply Nat.lt_succ_of_le
  have hx := abs_le.mp h
  have ht : ((cell M x : ℕ) : ℝ) ≤ 4*(x+M) := Nat.floor_le (by linarith)
  exact_mod_cast (show ((cell M x : ℕ) : ℝ) ≤ 8*M by linarith)

theorem close {x y : ℝ} {M : ℕ} (hx : |x| ≤ M) (hy : |y| ≤ M)
    (he : cell M x = cell M y) : |x-y| < 1/4 := by
  have ha := Nat.floor_le (show 0 ≤ 4*(x+M) by linarith [(abs_le.mp hx).1])
  have hb := Nat.floor_le (show 0 ≤ 4*(y+M) by linarith [(abs_le.mp hy).1])
  have hc := Nat.lt_floor_add_one (4*(x+M))
  have hd := Nat.lt_floor_add_one (4*(y+M))
  unfold cell at he
  rw [he] at ha hc
  rw [abs_lt]
  constructor <;> linarith

variable (F : Type) [Field F] [NumberField F]

def ball (M : ℕ) : Finset F := (Embeddings.finite_of_norm_le F ℂ M).toFinset

theorem mem {M : ℕ} {x : F} :
    x ∈ ball F M ↔ IsIntegral ℤ x ∧ ∀ σ : F →+* ℂ, ‖σ x‖ ≤ M :=
  Set.Finite.mem_toFinset _

def code (M : ℕ) (x : ↥(ball F M)) (σ : F →+* ℂ) : Fin (8*M+1) × Fin (8*M+1) :=
  let h := ((mem F).mp x.property).2 σ
  (⟨cell M (σ x.val).re,cell_size ((Complex.abs_re_le_norm _).trans h)⟩,
   ⟨cell M (σ x.val).im,cell_size ((Complex.abs_im_le_norm _).trans h)⟩)

theorem injective (M : ℕ) : Function.Injective (code F M) := by
  intro x y he
  obtain ⟨ix,hx⟩ := (mem F).mp x.property
  obtain ⟨iy,hy⟩ := (mem F).mp y.property
  have h (σ : F →+* ℂ) : ‖σ (x.val-y.val)‖ < 1 := by
    have ha := close ((Complex.abs_re_le_norm _).trans (hx σ))
      ((Complex.abs_re_le_norm _).trans (hy σ))
      (congrArg (fun z => z.1.val) (congrFun he σ))
    have hb := close ((Complex.abs_im_le_norm _).trans (hx σ))
      ((Complex.abs_im_le_norm _).trans (hy σ))
      (congrArg (fun z => z.2.val) (congrFun he σ))
    rw [map_sub]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re,Complex.sub_im]
    linarith
  apply Subtype.ext
  by_contra hn
  obtain ⟨k,hk,he⟩ := Embeddings.pow_eq_one_of_norm_le_one F ℂ (sub_ne_zero.mpr hn)
    (ix.sub iy) (fun σ => (h σ).le)
  let σ : F →+* ℂ := Classical.arbitrary _
  have hh := pow_lt_one₀ (norm_nonneg _) (h σ) hk.ne'
  rw [← norm_pow,← map_pow,he,map_one,norm_one] at hh
  exact lt_irrefl _ hh

def dimension := 2*Fintype.card (F →+* ℂ)

theorem volume (M : ℕ) : #(ball F M) ≤ (8*M+1)^dimension F := by
  have ht := Fintype.card_le_of_injective (code F M) (injective F M)
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,←sq,←pow_mul] at ht
  exact ht

end Mesh
namespace Mesh
variable (F : Type) [Field F] [NumberField F]

def allot (N : ℕ) := (8*N+1+12)*dimension F

theorem compressed (m N : ℕ) :
    #(ball F (N*(2^(4*m))^3)) ≤ 2^(allot F N*(m+1)) := by
  have hk : 8*(N*(2^(4*m))^3)+1 ≤ 2^(8*N+1+4*m*3) := by
    rw [pow_add, pow_mul 2 (4*m) 3]
    have hu := Nat.mul_le_mul_right ((2^(4*m))^3)
      (Nat.lt_two_pow_self (n := 8*N+1)).le
    linarith only [hu,show 0 < ((2:ℕ)^(4*m))^3 by positivity]
  refine (volume F _).trans ((Nat.pow_le_pow_left hk _).trans ?_)
  rw [←pow_mul]
  unfold allot
  exact Nat.pow_le_pow_right (by decide) (by
    linarith only [Nat.zero_le (N*m*dimension F),Nat.zero_le (m*dimension F), Nat.zero_le (dimension F)])

end Mesh
end CoprimeSums
