module

public import PrimeWords.Rows
public import PrimeWords.Align

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {s K H : ℕ}

structure Axis (s K H : ℕ) where
  u : Fin s → ℕ
  v : Fin s → ℕ
  ε : Fin s → ℤ
  c : Fin s
  inj : Function.Injective u
  units : ∀ i, ε i = 1 ∨ ε i = -1
  origin : u c = 0 ∧ ε c = 1
  min : ∀ i, v c ≤ v i + K*u i
  cancel : ∀ k : ℕ, 0 < k → k ≤ K → ∀ F : ℕ → ℤ, ∑ i, ε i * F (v i+k*u i) = 0
  late : ∀ k : ℕ, K < k → k ≤ H → Function.Injective (fun i => v i+k*u i)

theorem axes (g H : ℕ) : Nonempty (Axis (12^g) (4*g) H) := by
  obtain ⟨I,hI,u,v,e,hc,hu,hb,⟨c,h₁,h₂,h₃⟩,h₄,h₅⟩ := compressed g H
  let r := (Fintype.equivFinOfCardEq hc).symm
  let C := univ.sup fun i => (v i).toNat
  have hC (i) : v i ≤ (C:ℤ) := by
    have hi : (v i).toNat ≤ C := le_sup (f:=fun i => (v i).toNat) (mem_univ i)
    omega
  let U := fun i => (u (r i)).toNat
  let V := fun i => ((C:ℤ)-v (r i)).toNat
  have he (k : ℕ) i : (↑(V i+k*U i) : ℤ) = C + (k*u (r i)-v (r i)) := by
    unfold V U
    push_cast
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hC _)),Int.toNat_of_nonneg (hb _).1]
    ring
  have hz : V (r.symm c) = C := by simp [V,h₂]
  refine ⟨U,V,fun i => e (r i),r.symm c,?_,fun i => (hb _).2.2.2,
    by simp [U,h₁,h₃],?_,?_,?_⟩
  · intro i j h
    apply r.injective
    apply hu
    change (u (r i)).toNat = (u (r j)).toNat at h
    have := (hb (r i)).1
    have := (hb (r j)).1
    omega
  · intro i
    rw [hz]
    apply Nat.cast_le (α:=ℤ) |>.mp
    rw [he]
    push_cast
    linarith [(hb (r i)).2.2.1]
  · intro k hk ht F
    let f := fun a : ℤ => F ((C:ℤ)+a).toNat
    have eq := h₄ k (by omega) f
    rw [← r.sum_comp (fun i => e i * f (k*u i-v i))] at eq
    convert eq using 1
    apply sum_congr rfl
    intro i _
    dsimp only [f]
    rw [← he,Int.toNat_natCast]
  intro k hk ht i j h
  apply r.injective
  apply h₅ k (by omega) (by omega)
  have hh := congrArg Nat.cast (α:=ℕ) (β:=ℤ) h
  rw [he,he] at hh
  exact add_left_cancel hh

namespace Axis

def proj (r : Axis s K H) (k : ℕ) (i : Fin s) := r.v i + k*r.u i

theorem equal_sum (r : Axis s K H) (k : ℕ) (hk : 0 < k) (hu : k ≤ K)
    (F : Fin s → ℤ) (h : ∀ i j, r.proj k i = r.proj k j → F i = F j) :
    ∑ i, r.ε i * F i = 0 := by
  classical
  let f := Function.extend (r.proj k) F (fun _ => 0)
  convert r.cancel k hk hu f using 1
  apply sum_congr rfl
  intro i _
  congr 1
  change F i = f (r.proj k i)
  unfold f Function.extend
  split
  · next he => exact h _ _ (Classical.choose_spec he).symm
  · next he => exact (he ⟨i,rfl⟩).elim

end Axis

end PrimeWords
