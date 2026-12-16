module

public import CoprimeSums.Choice

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World

theorem outweigh (A C z L : ℕ) :
    ∃ p : ℕ, L ≤ 2^p ∧ A*(2310+(p+3)*z+2*C) < 2^p := by
  let k := L+A*(2310+4*z+2*C)
  have hk : k < 2^k := Nat.lt_two_pow_self
  have ha : A*(2310+4*z+2*C) < 2^k := by omega
  refine ⟨k+k,(show L ≤ 2^k by omega).trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  rw [pow_add]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left A ?_ |>.trans
    (le_of_eq (mul_assoc A (2310+4*z+2*C) (2^k)).symm)) (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _))
  linarith only [Nat.mul_le_mul_right z (show k+k+3 ≤ 4*2^k by omega),
    Nat.le_mul_of_pos_right C (Nat.two_pow_pos k),Nat.two_pow_pos k]

theorem budget_upper (w : World) (p C z : ℕ) :
    w.limit (p+2) C z ≤ (2310+(p+3)*z+2*C)*w.H := by
  have hs : (w.m+1)*w.D ≤ w.H := by
    refine (Nat.mul_le_mul_right _ (show w.m+1 ≤ w.D by rw [w.Dm]; exact Nat.lt_two_pow_self)).trans ?_
    rw [←sq]
    exact w.square_le
  unfold limit
  linarith only [Nat.mul_le_mul_left C hs]

theorem no_small {S : Set ℕ} (hi : S.Infinite) (hp : ∀ n ∈ S, 1 < n)
    (hc : S.Pairwise Nat.Coprime) {q R : ℕ} (hq : 0 < q) (hr : 0 < R)
    {ι F : Type} [Fintype ι] [Field F] [CharZero F] (color : ℕ → ι) (f : ι → ℕ → F)
    (ha : ∀ n ∈ S, ∃ r ∈ Icc 1 q, f (color n) (r%q) ≠ 0)
    {α : F} (hα : α ≠ 0) {T : ℕ → F} (hT : Recur α (digit S q color f) T)
    (C : ℕ) (h : ∀ w : World, w.S = S → R ≤ w.H →
      ∃ E : Finset F, #E ≤ 2^(C*(w.m+1)) ∧ w.small q R ↑E T) : False := by
  obtain ⟨p,hp',hb⟩ := outweigh (expense q R) C (Fintype.card ι)
    (32+Fintype.card ι+R+2*q+(avoidFactor q+1)+margin q*R)
  let n := 2^p
  have hn : 2^p ≤ 2^(2*n) := by
    have : p < n := Nat.lt_two_pow_self
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨w,hw,hm,hs⟩ := choose hi hp hc (2*n) ι (by omega)
  have hd : w.D = 2^(2*n) := by rw [w.Dm,hm]
  obtain ⟨a,hc',j,hj,hj'⟩ := w.abundant color hs
  have hjS := ((w.init j).mp (w.large_sub hj)).1
  rw [hw] at hjS
  obtain ⟨r,hr',ha'⟩ := ha j hjS
  rw [hj'] at ha'
  have hf : w.Fit q r := ⟨hr', (Nat.mul_le_mul_right w.D (show 2*q ≤ w.D by omega)).trans
    (by rw [←sq]; exact w.square_le)⟩
  obtain ⟨E,he,he'⟩ := h w hw ((show R ≤ w.D by omega).trans w.hd)
  rw [←hw] at hT
  have hmp : w.m+1 ≤ 2^(p+2) := by
    rw [hm,pow_add]; change 2*n+1 ≤ n*4
    have : 0 < n := Nat.two_pow_pos _
    omega
  have hbits := budget_bits hf (mem_Icc.mpr ⟨hq,by omega⟩) hr f ha' hα hT hc' E he' hmp he
  have hlo := w.lower (q := q) hr hm ((show avoidFactor q+1 ≤ n by omega).trans (Nat.lt_two_pow_self.le)) (by omega)
  have hup := hbits.trans (w.budget_upper p C (Fintype.card ι))
  have hlt := Nat.mul_lt_mul_of_pos_right hb w.hh
  exact hlt.not_ge (by
    rw [mul_assoc,mul_comm (2^p)]
    exact hlo.trans (Nat.mul_le_mul_left _ hup))

end World
end CoprimeSums
