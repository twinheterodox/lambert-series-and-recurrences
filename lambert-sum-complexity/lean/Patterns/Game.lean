module
public import Patterns.Imprint

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Gcd bookkeeping adapted from Hong's Grid257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}

def weight (s t N : ℕ) := 2*s*N+2*t*N
def small (r W j : ℕ) := Nat.gcd (r+j) W

structure Game (A : Set ℕ) (a t L X : ℕ) {K H s l M Z W₀ r₀ : ℕ}
    (B : Bundle K H s l M Z W₀ r₀ (s/2)) (σ : B.Idx → Bool) where
  origin : Origin a L H W₀ r₀
  low : K < L
  high : L ≤ H
  d : B.Idx → ℕ
  r : ℕ
  Y : ℕ
  marks : Marks A a t Y σ d
  tall' : 2*tall B.h H ≤ Y
  high' : X ≤ Y
  big : B.W ≤ Y
  stamp : Imprint B.h L B.W B.r r d

namespace Game
variable (g : Game A a t L X B σ)

theorem create (ho : Origin a L H W₀ r₀) (hl : K < L) (hh : L ≤ H)
    (A : Set ℕ) (t X : ℕ) (σ : B.Idx → Bool) : Nonempty (Game A a t L X B σ) := by
  let Y := X+B.W+2*tall B.h H
  obtain ⟨d,hd⟩ := mark A a t Y σ
  obtain ⟨_,_,_,r,h⟩ := hd.augment B.modpos (by unfold Y; omega) B.r L B.h
  exact ⟨ho,hl,hh,d,r,Y,hd,by unfold Y; omega,by unfold Y; omega,by unfold Y; omega,h⟩

def W := B.W * extra g.d

theorem cop : B.W.Coprime (extra g.d) :=
  (g.marks.augment B.modpos g.big B.r L B.h).2.1

theorem pos : 0 < g.W :=
  Nat.mul_pos B.modpos (g.marks.augment B.modpos g.big B.r L B.h).1

theorem previous {i : B.Idx} (hy : At g.r g.W y (B.h i j)) : At B.r B.W y (B.h i j) :=
  (hy.of_dvd (dvd_mul_right _ _)).change g.stamp.old (Int.ModEq.refl _)

theorem facts {i : B.Idx} (hj : 1 ≤ j) (hH : j ≤ H) (hy : At g.r g.W y (B.h i j)) :
    Spare g.W (Nat.gcd y g.W) ∧ ∃ E : Finset ℕ,
      B.path i ⊆ E ∧ E.card ≤ s*2^M ∧ (∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ p ∣ B.W) ∧
      Nat.gcd y g.W = small r₀ W₀ j * bulk E * (if j = L then g.d i else 1) ∧
      (K < j → E = B.path i) := by
  obtain ⟨h₁,E,hs,hc,hp,he,hl⟩ := (B.line i).read j hj hH y (g.previous hy)
  obtain ⟨h₂,he'⟩ := g.marks.read g.stamp g.tall' (by have := g.low; omega) g.high hj hH
    (fun v h => by
      obtain ⟨hi,hj⟩ := B.unique v i L j g.low g.high hj hH h.symm
      exact ⟨hi.symm,hj.symm⟩) hy
  rw [W,g.cop.gcd_mul]
  exact ⟨h₁.mul h₂ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),
    E,hs,hc,hp,by rw [he,he']; rfl,hl⟩

theorem tau_bound {i : B.Idx} (hy : At g.r g.W y (B.h i j)) :
    tau (Nat.gcd y g.W) ≤ ((j:ℝ)+1)*(j+2)*2^weight s t (Fintype.card B.Idx) := by
  obtain ⟨Y,hY,hco,hb⟩ := B.growth
  obtain ⟨hv,_,he,_⟩ := g.marks.augment B.modpos g.big B.r L B.h
  have hYp : 0 < Y := Nat.pos_of_dvd_of_pos (hY ▸ dvd_mul_left _ _) B.modpos
  have h₀ := Nat.gcd_pos_of_pos_right y hYp
  have h₁ := Nat.gcd_pos_of_pos_right y hv
  have h₂ := Nat.mul_pos h₀ h₁
  have hh : Ω (Nat.gcd y Y * Nat.gcd y (extra g.d)) ≤ weight s t (Fintype.card B.Idx) := by
    rw [Ω_mul h₀ h₁]
    exact Nat.add_le_add ((Ω_mono (Nat.gcd_dvd_right _ _) hYp).trans hb)
      ((Ω_mono (Nat.gcd_dvd_right _ _) hv).trans he)
  rw [W,g.cop.gcd_mul,hY,hco.gcd_mul,mul_assoc,B.prev i j y (g.previous hy)]
  exact (tau_mul _ _).trans (mul_le_mul ((tau_le_self _).trans (by exact_mod_cast g.origin.growth j))
    ((tau_pow h₂).trans (pow_le_pow_right₀ (by norm_num) hh)) (by unfold tau; positivity)
    (by positivity))

end Game
end Signal

end Patterns
