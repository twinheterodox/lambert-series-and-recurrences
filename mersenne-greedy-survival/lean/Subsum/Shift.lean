module
public import Subsum.Centers

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m L N J H h X : ℕ} {T : Finset ℕ} {P : ℝ}

theorem odd_miss (hr : Ready D m L N J H h) (hx : 2*X ≤ N)
    (s : Bool) (j : ℤ) (ho : ∀ a ∈ T, Odd a)
    (he : ∀ a ∈ T, Miss m X (shifted D s a j - P)) :
    (#T:ℝ) ≤ X*(110*2^D*u m*u (12*h*H)) := by
  let f (a : ℕ) := (↑(a/2) : ℤ)+j
  have hi : Set.InjOn f T := by
    intro a ha b hb h
    have h₁ := Nat.odd_iff.mp (ho a ha)
    have h₂ := Nat.odd_iff.mp (ho b hb)
    unfold f at h
    omega
  rw [← card_image_of_injOn hi]
  refine periodic_miss (s:=s) (c:=P-1/(2*(modulus D s:ℝ))) hr hx ?_
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  convert he a ha using 1
  unfold shifted f
  have hh : (a:ℝ) = 2*↑(a/2:ℕ)+1 := by
    have := Nat.odd_iff.mp (ho a ha)
    exact_mod_cast (show a = 2*(a/2)+1 by omega)
  rw [Int.cast_add,Int.cast_natCast,hh]
  ring

def moves (H : ℕ) := (univ : Finset Bool) ×ˢ Icc (-(2^H) : ℤ) (2^H)

theorem moves_size (H : ℕ) : (#(moves H):ℝ) ≤ 6*2^H := by
  rw [moves,card_product,Int.card_Icc]
  simp only [card_univ,Fintype.card_bool]
  have hp : 1 ≤ (2:ℤ)^H := one_le_pow₀ (by norm_num)
  exact_mod_cast (show 2*((2:ℤ)^H+1- -(2^H)).toNat ≤ 6*2^H by
    have ht : (2:ℤ)^H = ↑(2^H:ℕ) := by norm_cast
    omega)

def denied (x : ℝ) (X : ℕ) := ¬ Pass x X

theorem shift_bound (hr : Ready D m L N J H h) (hx : 2*X ≤ N)
    (hp : 0 ≤ P) (hu : P+u m ≤ E) (he : (32:ℝ)*2^H ≤ 2^D*u m)
    (hs : ∀ a ∈ centers D m P, ∃ bj ∈ moves H, ¬ Pass (shifted D bj.1 a bj.2) X)
    (ha : ∀ x, P ≤ x → x ≤ P+u m → ¬ Pass x X → Miss m X (x-P)) :
    (#(centers D m P):ℝ) ≤ (6*2^H) * (X*(110*2^D*u m*u (12*h*H))) := by
  refine (union_cost (T:=moves H) (fun bj a => denied (shifted D bj.1 a bj.2) X) hs ?_).trans
    (mul_le_mul_of_nonneg_right (moves_size _) (by have := up m; have := up (12*h*H); positivity))
  intro bj hb
  have hj := abs_le.mpr (mem_Icc.mp (mem_product.mp hb).2)
  refine odd_miss hr hx bj.1 bj.2 (P:=P) (fun a hg =>
    (center_mem hr.large hp hu (mem_filter.mp hg).1).2.2.1) ?_
  intro a hg
  have h₁ := shifts_inside hr.large hp hu (mem_filter.mp hg).1 bj.1 hj he
  exact ha _ h₁.1 h₁.2 (mem_filter.mp hg).2

end Subsum
