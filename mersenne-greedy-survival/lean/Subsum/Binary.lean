module
public import Subsum.Zone

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {A : Finset ℕ} {i L D : ℕ} {z : ℝ}

def digits (A : Finset ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => (if i ∈ A then 2^L else 0) + digits A (i+1) L

theorem digits_spec (A : Finset ℕ) (i L : ℕ) :
    (2:ℝ)^L * piece A i L = digits A i L := by
  induction L generalizing i with
  | zero => simp [piece,digits]
  | succ L ih =>
    rw [pow_succ,piece,digits,pulse,Nat.cast_add,← ih]
    split <;> push_cast <;> ring

theorem binary {j : ℕ} (hj : j < 2^D) : ∃ A ∈ words D, piece A 1 D = j * u D := by
  let f (A : Finset ℕ) := digits A 1 D
  have hm : Set.MapsTo f (words D) (range (2^D)) := by
    intro A _
    refine mem_range.mpr (Nat.cast_lt (α:=ℝ) |>.mp ?_)
    rw [show f A = digits A 1 D from rfl,← digits_spec,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_lt_of_lt_one_right (by positivity) (by linarith [(piece_bounds A 1 D).2,up D])
  have hi : Set.InjOn f (words D) := by
    intro A ha B hb he
    have hh : piece A 1 D = piece B 1 D := mul_left_cancel₀
      (by positivity : (2:ℝ)^D ≠ 0) (by rw [digits_spec,digits_spec]; exact congrArg Nat.cast he)
    exact word_close ha hb (by rw [hh,sub_self,abs_zero]; exact up D)
  obtain ⟨A,ha,rfl⟩ := surjOn_of_injOn_of_card_le f hm hi
    (by rw [words_card,card_range]) (show j ∈ (↑(range (2^D)) : Set ℕ) from mem_range.mpr hj)
  refine ⟨A,ha,?_⟩
  change _ = (digits A 1 D:ℝ)*u D
  rw [← digits_spec,u]
  field_simp

def Encodes (A : Finset ℕ) (D : ℕ) (z : ℝ) :=
  piece A 1 D ≤ z ∧ z ≤ piece A 1 D + u D

theorem encode (hz : 0 ≤ z) (hz' : z < 1) (D : ℕ) : ∃ A ∈ words D, Encodes A D z := by
  have hn : ⌊z*2^D⌋₊ < 2^D := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_of_lt_one_left (by positivity) hz'
  obtain ⟨A,ha,he⟩ := binary hn
  refine ⟨A,ha,?_⟩
  have ht := Nat.floor_le (by positivity : 0 ≤ z*2^D)
  have hu := Nat.lt_floor_add_one (z*2^D)
  rw [Encodes,he,u]
  constructor <;> field_simp <;> linarith

theorem window (he : Encodes A D z) (hi : 0 < i) (hu : i+L ≤ D+1) :
    ∃ k : ℤ, 0 ≤ 2^(i-1)*z - k - piece A i L ∧
      2^(i-1)*z - k - piece A i L ≤ u L := by
  let t := i-1
  have hit : 1+t = i := by unfold t; omega
  have hd : t+L ≤ D := by omega
  have hb := piece_in A hd
  have heq := piece_add A 1 t L
  rw [hit] at heq
  have hz : piece A 1 (t+L) ≤ z := hb.1.trans he.1
  have hx : z ≤ piece A 1 (t+L)+u (t+L) := by
    have ha := piece_add A 1 (t+L) (D-(t+L))
    have hp := uadd (t+L) (D-(t+L))
    rw [Nat.add_sub_of_le hd] at ha hp
    have ht := (piece_bounds A (1+(t+L)) (D-(t+L))).2
    have hh := mul_le_mul_of_nonneg_left ht (up (t+L)).le
    linarith [he.2]
  rw [heq] at hz hx
  rw [uadd] at hx
  refine ⟨digits A 1 t,?_⟩
  rw [Int.cast_natCast,← digits_spec]
  change 0 ≤ 2^t*z - 2^t*piece A 1 t - piece A i L ∧ _
  have h : (2:ℝ)^t * u t = 1 := by simp [u]
  have h₁ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)^t)
  have h₂ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^t)
  rw [mul_add,← mul_assoc,h] at h₁
  rw [mul_add,mul_add,← mul_assoc,h,← mul_assoc,h] at h₂
  change _ ∧ 2^t*z - 2^t*piece A 1 t - piece A i L ≤ u L
  constructor <;> linarith

end Subsum
