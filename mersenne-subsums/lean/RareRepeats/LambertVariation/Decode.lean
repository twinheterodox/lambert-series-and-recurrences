module

public import RareRepeats.LambertVariation.Sharp

@[expose] public section
noncomputable section
namespace LambertVariation.Sequence
open Finset Real
open scoped Classical

variable {f : ℕ → ℤ} {b m m' K d : ℕ} (A : Sequence b f)

def meter (m : ℕ) := Classical.choose (A.whole m)

theorem meter_cast (m : ℕ) : (A.meter m:ℝ) = A.L * reading b f m :=
  (Classical.choose_spec (A.whole m)).symm

theorem step (m : ℕ) :
    (b:ℤ) * A.meter m = A.L * contribution f (m+1) + A.meter (m+1) := by
  have hn := A.hb
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [A.meter_cast,A.meter_cast,A.split_read m 1,sum_range_one]
  simp only [zero_add,pow_one]
  field_simp

theorem transcribe
    (h : ∀ j ∈ Icc 1 K, contribution f (m+j) ≡ contribution f (m'+j) [ZMOD (b:ℤ)^j]) :
    A.meter (m+K) ≡ A.meter (m'+K) [ZMOD (b:ℤ)^K] := by
  induction K with
  | zero => simp [Int.ModEq]
  | succ K ih =>
    have hi := ih (fun j hj => h j (mem_Icc.mpr
      ⟨(mem_Icc.mp hj).1,Nat.le_succ_of_le (mem_Icc.mp hj).2⟩))
    have hs := Int.ModEq.mul_left' (c:=(b:ℤ)) hi
    rw [A.step,A.step,← pow_succ',Nat.add_assoc m K 1,Nat.add_assoc m' K 1] at hs
    exact ((h (K+1) (by simp)).mul_left (A.L:ℤ)).add_left_cancel hs

def pulse (m K : ℕ) := (b:ℤ)*A.meter (m+K)

theorem pulse_cast (m K : ℕ) : (A.pulse m K:ℝ) =
    A.L * ((contribution f (m+(K+1)):ℝ) + reading b f (m+(K+1))) := by
  rw [pulse,A.step,Int.cast_add,A.meter_cast,Int.cast_mul,Int.cast_natCast,add_assoc,mul_add]

theorem pulse_nn (m K : ℕ) : 0 ≤ A.pulse m K := by
  have h : (0:ℝ) ≤ A.pulse m K := by
    rw [A.pulse_cast]
    exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (by exact_mod_cast A.count_nn _) (A.read_nn _))
  exact_mod_cast h

theorem same
    (h : ∀ j ∈ Icc 1 K, contribution f (m+j) ≡ contribution f (m'+j) [ZMOD (b:ℤ)^j])
    (hm : A.pulse m K < (b:ℤ)^(K+1)) (hm' : A.pulse m' K < (b:ℤ)^(K+1)) :
    A.pulse m K = A.pulse m' K := by
  have hs : A.pulse m K ≡ A.pulse m' K [ZMOD (b:ℤ)^(K+1)] := by
    rw [pow_succ']
    exact Int.ModEq.mul_left' (A.transcribe h)
  rwa [Int.ModEq,Int.emod_eq_of_lt (A.pulse_nn _ _) hm,
    Int.emod_eq_of_lt (A.pulse_nn _ _) hm'] at hs

end LambertVariation.Sequence
