module

public import CoprimeSums.Exceptions

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
open Sieve

/-- T contains the initial segment of the active set. -/
structure World where
  S : Set ℕ
  cop : S.Pairwise Nat.Coprime
  pos : ∀ n ∈ S, 1 < n
  m : ℕ
  D : ℕ
  H : ℕ
  X : ℕ
  Dm : D = 2^m
  Hm : H = 2^(4*m)
  hx : 2 * H * D.factorial^2 ≤ X
  T : Finset ℕ
  init : ∀ n, n ∈ T ↔ n ∈ S ∧ n ≤ X
  size : #T = 2^H

namespace World
variable (w : World)

def Y := w.X ^ (2^w.H)
def Z := cap w.Y w.H
def Q := w.D.factorial^2 * ∏ n ∈ w.T, n
def E := (Ioc w.X w.Y).filter fun n => n ∈ w.S ∧ n.Coprime w.D.factorial
def F := (Ioc w.Y w.Z).filter fun n => n ∈ w.S ∧ n.Coprime w.D.factorial
def G := (exceptional_finite w.cop w.D).toFinset.filter fun n => w.X < n
def rest := {n ∈ w.S | w.X < n ∧ n.Coprime w.D.factorial}

theorem mem_G {n : ℕ} :
    n ∈ w.G ↔ n ∈ w.S ∧ w.X < n ∧ ¬n.Coprime w.D.factorial := by
  simp [G,exceptional,and_left_comm,and_comm]

theorem hm : w.m+1 ≤ w.H := by
  rw [w.Hm]
  exact Nat.succ_le_of_lt ((show w.m ≤ 4*w.m by omega).trans_lt (Nat.lt_two_pow_self))

theorem hd : w.D ≤ w.H := by
  rw [w.Dm,w.Hm]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem hh : 0 < w.H := (show 0 < w.m+1 by omega).trans_le w.hm

theorem full {n : ℕ} (hn : n ∈ w.S) (hx : w.X < n) :
    n.Coprime (∏ i ∈ w.T, i) := by
  refine Nat.Coprime.prod_right fun i hi => w.cop hn ((w.init i).mp hi).1 ?_
  have := ((w.init i).mp hi).2
  omega

theorem normal {n : ℕ} (hn : n ∈ w.rest) : n.Coprime w.Q :=
  (hn.2.2.pow_right 2).mul_right (w.full hn.1 hn.2.1)

theorem bands : Bands w.H w.m w.X w.Y w.Q w.Z w.E w.F w.G := by
  have hD := Nat.factorial_pos w.D
  have he : 2*w.H ≤ w.X :=
    (Nat.le_mul_of_pos_right _ (pow_pos hD 2)).trans w.hx
  have hy : w.X ≤ w.Y := Nat.le_self_pow (by positivity) _
  refine ⟨w.hm,w.Hm,he,rfl,rfl,w.cop.mono ?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with he|hg
    · rcases mem_union.mp he with hf|hf <;> exact (mem_filter.mp hf).2.1
    exact (w.mem_G.mp hg).1
  · intro i hi
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hi
    exact ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2,w.normal ⟨hb,(mem_Ioc.mp ha).1,hc⟩⟩
  · intro i hi
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hi
    exact ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2,w.normal ⟨hb,hy.trans_lt (mem_Ioc.mp ha).1,hc⟩⟩
  · intro i hi
    obtain ⟨hs,hl,_⟩ := w.mem_G.mp hi
    refine ⟨(Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt hl))).mpr ?_,hl⟩
    refine le_trans (Nat.mul_le_mul_left _ ?_) (w.hx.trans hl.le)
    rw [Nat.gcd_comm, Q, (w.full hs hl).symm.gcd_mul_right_cancel]
    exact Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)
  · exact (exceptional_card w.cop w.D w.G fun n hn =>
      (Set.Finite.mem_toFinset _).mp (mem_filter.mp hn).1).trans w.hd

theorem mem_EF {n : ℕ} : n ∈ w.E ∪ w.F ↔ n ∈ w.rest ∧ n ≤ w.Z := by
  obtain ⟨_,h1,h2⟩ := w.bands.order
  simp only [E,F,rest,mem_union,mem_filter,mem_Ioc,Set.mem_ofPred_eq]
  grind

theorem qpos : 0 < w.Q := by
  have hh := Nat.factorial_pos w.D
  exact Nat.mul_pos (pow_pos hh _) (prod_pos fun i hi => Nat.zero_lt_of_lt
    (w.pos i ((w.init i).mp hi).1))

theorem qle : w.Q ≤ w.Z := by
  have hp : w.D.factorial^2 ≤ w.X :=
    (Nat.le_mul_of_pos_left _ (by have := w.hh; omega)).trans w.hx
  have ht : ∏ n ∈ w.T, n ≤ w.Y := by
    refine (prod_le_prod (s := w.T) (g := fun _ => w.X)
      (fun i hi => ((w.init i).mp hi).2)).trans ?_
    simp [w.size,Y]
  refine (Nat.mul_le_mul (hp.trans w.bands.order.2.1) ht).trans ?_
  rw [← sq]
  exact Nat.pow_le_pow_right (by have := w.bands.order; omega)
    (by have := Nat.one_le_pow 2 w.H w.hh; omega)

end World
end CoprimeSums
