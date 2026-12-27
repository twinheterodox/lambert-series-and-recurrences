module
public import Subsum.Growth

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter
variable {D d K k : ℕ} {α : ℝ}

def cutoff (K d : ℕ) := 2^((K-16)*d)
def width (D : ℕ) (α : ℝ) := ⌈(D:ℝ)^α⌉₊

theorem exponent_room (hk : 64 ≤ K) (hd : K ≤ d) (hu : D < 2^(K*(d+1)))
    (ha : 0 ≤ α) (hb : K*α ≤ (K:ℝ)-32) :
    width D α * (2^d)^10 ≤ cutoff K d := by
  have hh : ((K*(d+1):ℕ):ℝ)*α ≤ ((K-26)*d:ℕ) := by
    have ht : (K:ℝ) ≤ d := by exact_mod_cast hd
    have hs := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (d:ℝ)+1)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    linarith
  have hv : width D α ≤ 2^((K-26)*d) := by
    apply Nat.ceil_le.mpr
    refine (Real.rpow_le_rpow (Nat.cast_nonneg D)
      (show (D:ℝ) ≤ 2^(K*(d+1)) by exact_mod_cast hu.le) ha).trans ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),Nat.cast_pow,Nat.cast_ofNat,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hh
  refine (Nat.mul_le_mul_right _ hv).trans ?_
  rw [← pow_mul,← pow_add,cutoff,Nat.mul_comm d 10]
  have he : K-26+10 = K-16 := by omega
  rw [← add_mul,he]

def slope (K k : ℕ) := 2*K*(k+1)+4

theorem depth_room (hd : 1 ≤ d) (hu : D < 2^(K*(d+1))) (k : ℕ) :
    2*(D+1)^k ≤ 2^(slope K k*d) := by
  refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hu k)).trans ?_
  rw [← pow_mul,← pow_succ',slope,add_mul,mul_add (2*K),mul_one,add_mul]
  apply Nat.pow_le_pow_right (by decide)
  have he := Nat.mul_le_mul_right k (Nat.mul_le_mul_left K (show d+1 ≤ 2*d by omega))
  linarith [Nat.zero_le (K*d)]

theorem choices (hk : 64 ≤ K) (ha : 0 ≤ α) (hb : K*α ≤ (K:ℝ)-32) (k : ℕ) :
    ∀ᶠ D : ℕ in atTop, let d := level K D
                        let h := slope K k*d
                        Layout D (cutoff K d) (2^h) (2^d) (width D α) h ∧
                          2*(D+1)^k ≤ 2^h := by
  have ht := level_top (by omega : 0 < K)
  let c := slope K k
  have hc : 4 ≤ c := by unfold c slope; omega
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop K),
    ht.eventually (linear_exp (240*c)),ht.eventually (growth_control (by omega : 0 < c))]
    with D hD hd hl hg
  let d := level K D
  change K ≤ d at hd
  have he := band_range (by omega : 0 < K) hD (show level K D = d from rfl)
  have hv : 4096 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ d)
  have hm : (2^d)^10 ≤ cutoff K d := by
    rw [cutoff,← pow_mul,mul_comm d]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d (by omega))
  have hu : 2^d ≤ cutoff K d := (le_self_pow₀ (by omega) (by decide)).trans hm
  have hp : 1 ≤ width D α := Nat.ceil_pos.mpr (by positivity)
  have hs : 240*(c*d) ≤ 2^d := by rw [← mul_assoc]; exact hl
  have hj : 2*(120*(c*d)) ≤ cutoff K d := by omega
  have hn : D ≤ 2^(c*d) := by
    refine he.2.le.trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold c slope
    have hx := Nat.mul_le_mul_right d (Nat.le_mul_of_pos_right (2*K) (by omega : 0 < k+1))
    linarith [Nat.mul_le_mul_left K (by omega : d+1 ≤ 2*d)]
  have hx : 3 ≤ c*d := by nlinarith
  obtain ⟨C,hC,hctrl⟩ := hg (cutoff K d) (2^(c*d)) hj le_rfl
  refine ⟨⟨hv,hp,show 120*(c*d) ≤ 2^d by omega,exponent_room hk hd he.2 ha hb,?_,?_,hx,hn,
    le_rfl,C,by rw [Nat.cast_pow,Nat.cast_ofNat]; exact hC,hctrl⟩,
    depth_room (by omega) he.2 k⟩
  · rw [cutoff,← pow_mul,← pow_add,mul_comm d,← add_mul,Nat.sub_add_cancel (by omega)]
    exact he.1
  · rw [← pow_mul,mul_comm d]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d
      (by omega : 42 ≤ K))).trans he.1

end Subsum
