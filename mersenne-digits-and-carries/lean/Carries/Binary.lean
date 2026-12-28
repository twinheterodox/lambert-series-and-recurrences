module
public import Carries.Coding

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def binary (f : Cut → ℝ) (u : Cut) := ∑' j : ℕ, q (j+1) * f (u+j)

variable {f : Cut → ℝ} {d : ℕ} {y : ℝ}

lemma binary_sum (hf : Continuous f) (u : Cut) :
    Summable (fun j : ℕ => q (j+1)*f (u+j)) := by
  obtain ⟨B,hB⟩ := isCompact_range hf |>.isBounded.exists_norm_le
  refine Summable.of_norm_bounded (q_tail.mul_right B).summable fun i => ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (q_pos _)]
  exact mul_le_mul_of_nonneg_left (hB _ (Set.mem_range_self _)) (q_pos _).le

lemma binary_step (hf : Continuous f) (u : Cut) :
    2*binary f u = f u + binary f (u+1) := by
  unfold binary
  rw [(binary_sum hf u).tsum_eq_zero_add,mul_add,← tsum_mul_left]
  congr 1
  · simp [q]
  refine tsum_congr fun i => ?_
  rw [Nat.cast_add,Nat.cast_one,show u+((i:Cut)+1) = u+1+i by abel,
    ← mul_assoc, show 2*q (i+1+1) = q (i+1) by unfold q; rw [pow_succ];ring]

lemma Cyl.binary {d} (hf : Cyl d f) : Cyl d (Carries.binary f) :=
  fun _ _ he => tsum_congr fun j => congrArg _ (hf (he.add j))

def Orbit (d : ℕ) (y : ℝ) (g : Cut → Phase) := Cyl d g ∧
    ∀ n : ℕ, g n = wrap (2^n*y)

lemma Cyl.orbit (hf : Cyl d f) (hd : 0 < d) (hi : ∀ u, wrap (f u) = 0) :
    Orbit d (Carries.binary f 0) (fun u => wrap (Carries.binary f u)) := by
  refine ⟨fun _ _ he => congrArg wrap (hf.binary he),?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ',mul_assoc,two_mul,wrap_add,← ih,← wrap_add,← two_mul,
      binary_step (hf.cont hd),wrap_add,hi,zero_add]

variable {g : Cut → Phase}

lemma Orbit.rot (ho : Orbit d y g) : Rot y d := by
  have he : g d = g (0:ℕ) := by simpa using ho.1.periodic 0
  rw [ho.2,ho.2,pow_zero,one_mul] at he
  have hz : wrap ((2^d-1)*y) = 0 := by rw [sub_mul,one_mul,wrap_sub,he,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  exact rot_iff.mpr ⟨n,by simpa using hn.symm⟩

end Carries
