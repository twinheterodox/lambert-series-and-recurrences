module
public import Multiplicity.Word
public import Multiplicity.Grid

@[expose] public section
namespace Multiplicity
open Finset LargeBases
noncomputable section
variable {b m n N : ℕ} {f : ℕ → ℕ} {u : ℕ → ℤ}

structure Endpoint (b m : ℕ) (f : ℕ → ℕ) : Prop where
  base : 2 ≤ b
  pos : 1 ≤ m
  rep : Represents b (1/(b:ℝ)^m) f

def H (b m : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  if m < n then ⌊tail f b (n-1)⌋ else 0
def bits (b m : ℕ) (f : ℕ → ℕ) := inverse (H b m f)

theorem inv_vanish {g : ℕ → ℤ} (h : ∀ d ≤ m, g d = 0) (hn : n ≤ m) :
    inverse g n = 0 := by
  apply sum_eq_zero
  intro d hd
  have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1
  rw [h d (h₁.trans hn),mul_zero]

theorem inv_start {g : ℕ → ℤ} (h : ∀ d ≤ m, g d = 0) : inverse g (m+1) = g (m+1) := by
  unfold inverse
  rw [sum_eq_single_of_mem (m+1) (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)]
  · simp
  intro d hd he
  have h₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1
  rw [h d (by omega),mul_zero]

theorem zeroH (b m : ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i ≤ m) : H b m f i = 0 :=
  ite_eq_right (not_lt.mpr hi)

variable (h : Endpoint b m f)
include h

theorem Endpoint.zero (hn : n ≤ m) : f n = 0 := by
  rcases Nat.eq_zero_or_pos n with he|he
  · rw [he]; exact h.rep.1
  exact skip h.base h.rep.2.1 h.rep.2.2.2.le he hn

theorem Endpoint.zeroF (hn : n ≤ m) : F f n = 0 := by
  exact sum_eq_zero fun d hd => h.zero ((Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hn)

theorem Endpoint.integralH (hn : m ≤ n) : (H b m f (n+1):ℝ) = tail f b n := by
  obtain ⟨z,hz⟩ := integral h.base (fun i => (h.rep.2.1 i).le) n
  have he : tail f b n = (((b:ℤ)^(n-m)-z:ℤ):ℝ) := by
    push_cast
    rw [hz,h.rep.2.2.2]
    have hb := h.base
    rw [show (b:ℝ)^n = (b:ℝ)^(n-m)*(b:ℝ)^m by rw [← pow_add,Nat.sub_add_cancel hn]]
    field_simp
    ring
  rw [H,ite_eq_left (show m < n+1 by omega),Nat.add_sub_cancel,he,Int.floor_intCast]

theorem Endpoint.start : bits b m f (m+1) = 1 := by
  rw [bits,inv_start (zeroH _ _ _)]
  have he : ∀ j ≤ m, tail f b j = (b:ℝ)^j * value f b := by
    intro j
    induction j with
    | zero => simp [initial]
    | succ j ih =>
      intro hj
      have ht := step h.base (fun i => (h.rep.2.1 i).le) j
      rw [h.zeroF hj,Nat.cast_zero,sub_eq_zero,ih (by omega)] at ht
      rw [← ht,pow_succ]
      ring
  apply Int.cast_injective (α:=ℝ)
  rw [h.integralH le_rfl,he _ le_rfl,h.rep.2.2.2,Int.cast_one]
  have := h.base
  field_simp

theorem Endpoint.positive (hn : m < n) : 0 < Z (bits b m f) n := by
  rw [bits,Z_inv (by omega)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  suffices (0:ℝ) < H b m f (j+1) by exact_mod_cast this
  rw [h.integralH (by omega)]
  have hm := h.pos
  have hb := h.base
  have hd : Data f b b := ⟨hb,fun i => (h.rep.2.1 i).le,h.rep.2.2.1,by
    rw [h.rep.2.2.2]
    exact fun hi => hi ⟨1/(b:ℚ)^m,by push_cast; rfl⟩⟩
  have ht := hd.strict (show 0 < j by omega)
  rw [initial,h.rep.2.2.2] at ht
  exact lt_trans (by positivity) ht

theorem Endpoint.affine (hn : m < n) :
    (f n:ℤ) = b * bits b m f n - V m (bits b m f) n := by
  let g := fun d => if m < d then Z (bits b m f) (d+1) else (0:ℤ)
  have he (d : ℕ) (hd : 0 < d) : Z (fun i => (b:ℤ) * bits b m f i - f i) d = g d := by
    have hz : Z (bits b m f) d = H b m f d := Z_inv hd
    have hf : (∑ i ∈ d.divisors, (f i:ℤ)) = F f d := by simp [F]
    change (∑ i ∈ d.divisors, ((b:ℤ) * bits b m f i - f i)) = _
    rw [sum_sub_distrib,← mul_sum,hf]
    unfold Z at hz
    rw [hz]
    by_cases hmd : m < d
    · unfold g
      rw [ite_eq_left hmd,bits,Z_inv (by omega)]
      apply Int.cast_injective (α:=ℝ)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      push_cast
      rw [h.integralH (by omega),h.integralH (by omega)]
      linear_combination step h.base (fun i => (h.rep.2.1 i).le) j
    · simp [g,hmd,zeroH b m f d (le_of_not_gt hmd),h.zeroF (le_of_not_gt hmd)]
  have hv : V m (bits b m f) n = (b:ℤ) * bits b m f n - f n :=
    invert.mp he n (by omega)
  omega

theorem Endpoint.segment (hv : ∀ n > m, n ≤ N → |V m (bits b m f) n| < (b:ℤ)) :
    Segment m N (bits b m f) := by
  refine ⟨fun i hi => inv_vanish (zeroH _ _ _) hi,h.start,fun n hn hN => ⟨h.positive hn,?_⟩⟩
  have he := h.affine hn
  have hb : (0:ℤ) < b := by have := h.base; omega
  have hf : (f n:ℤ) < b := by exact_mod_cast h.rep.2.1 n
  obtain ⟨hl,hu⟩ := abs_lt.mp (hv n hn hN)
  have hlo : 0 ≤ bits b m f n := nonneg_of_mul_nonneg_right
    (by by_contra! hneg; have := mul_le_mul_of_nonneg_left
          (show bits b m f n ≤ -1 by nlinarith) hb.le; omega) hb
  have hhi : bits b m f n < 2 := (mul_lt_mul_iff_of_pos_left hb).mp (by linarith)
  split
  · by_contra! heq
    rw [show bits b m f n = 0 by omega] at he
    omega
  · by_contra! heq
    rw [show bits b m f n = 1 by omega] at he
    omega
end
end Multiplicity
