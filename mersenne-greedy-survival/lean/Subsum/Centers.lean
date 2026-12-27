module
public import Subsum.Factors
public import Subsum.Periodic
public import Subsum.Intervals

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {D m H a : ℕ} {P : ℝ} {j : ℤ}

def jointMod (D : ℕ) : ℕ := 2*(2^(2*D)-1)

def centers (D m : ℕ) (P : ℝ) :=
  reduced (jointMod D) (2*2^D*(P+u m/4)) (2*2^D*(P+u m/2))

theorem joint_bounds (hd : 1 ≤ D) :
    0 < jointMod D ∧ jointMod D ≤ 2^(2*D+2) := by
  have hh : 2 ≤ 2^(2*D) :=
    (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*D by omega))
  rw [pow_add,jointMod]
  omega

theorem centers_bound (hd : 2048 ≤ D) (hp : 0 ≤ P)
    (he : (2:ℝ)^(D/2) * (8*D:ℝ) ≤ 2^D * u m) :
    2^D * u m ≤ (#(centers D m P):ℝ) * (8*D:ℝ) := by
  have ht := up m
  obtain ⟨hq,hq'⟩ := joint_bounds (D:=D) (by omega)
  have h₁ := (abs_le.mp (reduced_bound hq hq' hd
    (show 0 ≤ (2:ℝ)*2^D*(P+u m/4) by positivity)
    (show _ ≤ 2*2^D*(P+u m/2) from mul_le_mul_of_nonneg_left (by linarith) (by positivity)))).1
  have h₂ := (div_le_iff₀ (by positivity)).mp
    (ratio_lower (S:=(jointMod D).primeFactors) fun _ h => Nat.prime_of_mem_primeFactors h)
  have h₃ : (#(jointMod D).primeFactors:ℝ)+1 ≤ D := by
    exact_mod_cast (show #(jointMod D).primeFactors+1 ≤ D by
      have := few_factors hq hq' hd
      omega)
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃
    (le_trans (by positivity) (ratio_lower fun _ h => Nat.prime_of_mem_primeFactors h)))
  have hc := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (2:ℝ)^D*u m)
  have hs := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) D)
  unfold centers
  linarith [show 0 ≤ (2:ℝ)^D*u m by positivity]

theorem center_mem (hd : 1 ≤ D) (hp : 0 ≤ P) (hu : P+u m ≤ E)
    (ha : a ∈ centers D m P) :
    0 < a ∧ a < 2^(D+2) ∧ Odd a ∧ a.Coprime (2^(2*D)-1) ∧
    2*2^D*(P+u m/4) < (a:ℝ) ∧ (a:ℝ) ≤ 2*2^D*(P+u m/2) := by
  have ht := up m
  obtain ⟨hl,hh,hc⟩ := (reduced_mem (joint_bounds hd).1 (by positivity)).mp ha
  rw [jointMod,Nat.coprime_mul_iff_right,Nat.coprime_two_right] at hc
  refine ⟨Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hl),?_,hc.1,hc.2,hl,hh⟩
  have he : (a:ℝ) < 2^(D+2) := by
    rw [pow_add]
    linarith [mul_lt_mul_of_pos_left (show P+u m/2 < 2 by linarith [E_lt_two])
      (by positivity : 0 < (2:ℝ)^D)]
  exact_mod_cast he

theorem modulus_offset (_hd : 1 ≤ D) (s : Bool) :
    |(modulus D s:ℝ)-2^D| ≤ 1 := by
  unfold modulus
  split
  · push_cast; norm_num
  · rw [Nat.cast_sub (show 1 ≤ 2^D from Nat.one_le_pow _ _ (by decide))]
    push_cast
    norm_num

theorem shifts_inside (hd : 1 ≤ D) (hp : 0 ≤ P) (hu : P+u m ≤ E)
    (ha : a ∈ centers D m P) (s : Bool) (hj : |j| ≤ 2^H)
    (he : (32:ℝ)*2^H ≤ 2^D*u m) :
    P ≤ shifted D s a j ∧ shifted D s a j ≤ P+u m := by
  have hc := center_mem hd hp hu ha
  have hf := abs_le.mp (modulus_offset hd s)
  have hb : 0 < (modulus D s:ℝ) := by
    have h : (2:ℝ) ≤ 2^D := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
    linarith
  have h₁ := abs_le.mp (show |(j:ℝ)| ≤ 2^H by exact_mod_cast hj)
  have h₂ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=H)
  have ht := up m
  have h₃ := mul_le_mul_of_nonneg_right hf.2 hp
  have h₄ := mul_le_mul_of_nonneg_right hf.1 (add_nonneg hp ht.le)
  rw [shifted,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [E_lt_two]

end Subsum
