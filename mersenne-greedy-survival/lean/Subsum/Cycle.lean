module
public import Subsum.Binary

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {A : Finset ℕ} {D m L N J n y i : ℕ} {z c : ℝ} {s : Bool}

def flip (s : Bool) (x : ℝ) := if s then -x else x
def cyc (D : ℕ) (s : Bool) (z : ℝ) := ∃ k : ℤ, 2^D*z = k + flip s z
def turns (s : Bool) : ℕ → Bool
  | 0 => false
  | k+1 => if s then !(turns s k) else turns s k

theorem cyc.steps (hc : cyc D s z) (l : ℤ) (k : ℕ) :
    ∃ j : ℤ, 2^(D*k)*z = j + flip (turns s k) (z-l) := by
  obtain ⟨t,ht⟩ := hc
  induction k with
  | zero => exact ⟨l,by simp [turns,flip]⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    rw [Nat.mul_succ,pow_add,mul_assoc,ht,turns]
    cases s
    · refine ⟨2^(D*k)*t+j,?_⟩
      simp only [Bool.false_eq_true,ite_false,flip] at hj ⊢
      push_cast
      linarith
    · refine ⟨2^(D*k)*t-j,?_⟩
      simp only [flip,ite_true] at hj ⊢
      push_cast
      cases h : turns true k <;> simp [h] at hj ⊢ <;> linarith

theorem cyc.at_digit (hc : cyc D s z) (l : ℤ) (hi : 0 < i%D) :
    ∃ k : ℤ, 2^(i-1)*z = k + flip (turns s (i/D)) (2^(i%D-1)*(z-l)) := by
  obtain ⟨k,h⟩ := hc.steps l (i/D)
  have hd := Nat.mod_add_div i D
  refine ⟨2^(i%D-1)*k,?_⟩
  rw [show i-1 = i%D-1+D*(i/D) by omega,pow_add,mul_assoc,h]
  push_cast
  unfold flip
  split <;> ring

def phase (c : ℝ) (i : ℕ) := -(2^(i-1)*c)
def revs (s : Bool) (D i : ℕ) := turns s (i/D)

theorem periodic_projects {S : Finset ℕ} {H : ℕ} (hc : cyc D s z) (l : ℤ)
    (he : Encodes A D (z-l)) (hk : Pack D m L N J n H S) (c : ℝ) :
    projects S m L N (observe D L (phase c) (revs s D) A) (z-c) := by
  intro y hy i hi
  have hh := (hk.good y hy).inner hi
  obtain ⟨t,ht⟩ := hc.at_digit l (by omega : 0 < i%D)
  obtain ⟨k,hk⟩ := window (i:=i%D) (L:=L) he (by omega) (by omega)
  rw [mul_sub,ht,observe,phase,revs,flip]
  split
  · refine ⟨k-t,?_⟩
    push_cast
    exact abs_le.mpr (by constructor <;> linarith [up L])
  · refine ⟨-k-t,?_⟩
    push_cast
    exact abs_le.mpr (by constructor <;> linarith [up L])

theorem modulus_bounds (hd : 1 ≤ D) (s : Bool) :
    2^D ≤ 2 * modulus D s ∧ modulus D s ≤ 2*2^D := by
  have : 2 ≤ 2^D := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  unfold modulus
  split <;> omega

theorem cyclic (hd : 1 ≤ D) (s : Bool) (a : ℤ) :
    cyc D s (a / (modulus D s:ℝ)) := by
  have hp : (2:ℝ) ≤ 2^D := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  refine ⟨a,?_⟩
  unfold flip modulus
  split
  · push_cast
    field_simp
    ring
  · rw [Nat.cast_sub (show 1 ≤ 2^D from Nat.one_le_pow _ _ (by decide))]
    push_cast
    have hh : (2:ℝ)^D - 1 ≠ 0 := by linarith
    field_simp
    ring

end Subsum
