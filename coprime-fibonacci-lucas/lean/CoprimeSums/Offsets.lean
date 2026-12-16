module

public import CoprimeSums.Nearby

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
variable (w : World)

def avoidFactor (q : ℕ) := q.factorial * (q+1)
def margin (q : ℕ) := 2*(q+1)
def rows (q : ℕ) := (Icc 1 w.D).filter fun d => d.Coprime (avoidFactor q)
def power (q r d : ℕ) := Nat.findGreatest (fun k => 2*d*r*(q+1)^k ≤ w.H) w.H
def node (q r d : ℕ) := r*(q+1)^w.power q r d
def loc (q r d : ℕ) := d*w.node q r d

variable {w} {q r d e : ℕ}

structure Fit (w : World) (q r : ℕ) : Prop where
  range : r ∈ Icc 1 q
  bound : 2*q*w.D ≤ w.H

theorem Fit.qpos (h : w.Fit q r) : 0 < q :=
  (mem_Icc.mp h.range).1.trans (mem_Icc.mp h.range).2

theorem Fit.at_node (h : w.Fit q r) (d : ℕ) :
    0 < w.node q r d ∧ w.node q r d ≡ r [MOD q] := by
  have hp := (mem_Icc.mp h.range).1
  refine ⟨by unfold node; positivity,?_⟩
  have ha : q+1 ≡ 1 [MOD q] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).add_right 1
    |>.trans (by simp [Nat.ModEq])
  simpa only [node,one_pow, mul_one] using (ha.pow (w.power q r d)).mul_left r

theorem row_range (hd : d ∈ w.rows q) : d ∈ Icc 1 w.D := (mem_filter.mp hd).1

theorem row_cop (hd : d ∈ w.rows q) : d.Coprime (avoidFactor q) := (mem_filter.mp hd).2

theorem Fit.place (h : w.Fit q r) (hd : d ∈ w.rows q) :
    0 < w.loc q r d ∧ 2*w.loc q r d ≤ w.H ∧ w.H ≤ margin q * w.loc q r d := by
  obtain ⟨hp,hl⟩ := mem_Icc.mp (row_range hd)
  obtain ⟨hr,hrq⟩ := mem_Icc.mp h.range
  have ht : 2*d*r*(q+1)^0 ≤ w.H := by
    rw [pow_zero,mul_one,mul_right_comm]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrq) hl).trans h.bound
  have hu := Nat.findGreatest_spec (P := fun k => 2*d*r*(q+1)^k ≤ w.H) (Nat.zero_le w.H) ht
  change 2*d*r*(q+1)^w.power q r d ≤ w.H at hu
  have h0 := (h.at_node d).1
  refine ⟨Nat.mul_pos hp h0,by unfold loc node; linarith only [hu],?_⟩
  have he : w.power q r d < w.H := by
    calc
      _ < 2 ^ w.power q r d := Nat.lt_two_pow_self
      _ ≤ (q+1)^w.power q r d := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.le_mul_of_pos_left _ (show 0 < 2*d*r by positivity)).trans hu
  by_contra! hf
  have ht' : 2*d*r*(q+1)^(w.power q r d+1) ≤ w.H := by
    unfold loc node margin at hf
    rw [pow_succ]
    linarith
  exact (Nat.not_succ_le_self _) (Nat.le_findGreatest
    (P := fun k => 2*d*r*(q+1)^k ≤ w.H) he ht')

theorem Fit.separate (h : w.Fit q r) (hd : d ∈ w.rows q) (e : ℕ) :
    d ∣ w.loc q r e ↔ d ∣ e := by
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp (row_cop hd)
  have hc : d.Coprime (w.node q r e) :=
    (h1.of_dvd_right (Nat.dvd_factorial (mem_Icc.mp h.range).1 (mem_Icc.mp h.range).2)).mul_right
      (h2.pow_right _)
  exact hc.dvd_mul_right

theorem Fit.one (h : w.Fit q r) : Set.InjOn (w.loc q r) ↑(w.rows q) := by
  intro d hd e he hh
  exact Nat.dvd_antisymm ((h.separate hd e).mp (by rw [← hh]; exact dvd_mul_right _ _))
    ((h.separate he d).mp (by rw [hh]; exact dvd_mul_right _ _))

end World
end CoprimeSums
