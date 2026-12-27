module
public import Subsum.Bands

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

variable {a x C : ℝ} {k p q N L m : ℕ}

theorem power_limit (ha : 0 < a) (hk : 1 ≤ (k:ℝ)*a) (hq : 0 < q) (h : q^k ≤ N) :
    (q:ℝ) ≤ (N:ℝ)^a := by
  calc
    _ = (q:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (q:ℝ)^((k:ℝ)*a) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hq) hk
    _ ≤ _ := by
      rw [Real.rpow_natCast_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) ha.le

def loss (N L : ℕ) (a x : ℝ) := (N:ℝ)^(3*a)/x^L

theorem loss_nn (N L : ℕ) (a : ℝ) (hx : 0 < x) : 0 ≤ loss N L a x := by
  unfold loss; positivity

theorem pay (ha : 0 < a) (hx : 0 < x) (hk : 1 ≤ (k:ℝ)*a) (hp : 0 < p)
    (hq : 0 < q) (hn : p ≤ N) (hu : q^k ≤ N) (L : ℕ) :
    1 ≤ loss N L a x * (W a p * W 2 q * x^L) := by
  have hq' := power_limit ha hk hq hu
  have hp' := Real.rpow_le_rpow (by positivity : 0 ≤ (p:ℝ)) (Nat.cast_le.mpr hn) ha.le
  have he : (N:ℝ)^(3*a) = ((N:ℝ)^a)^3 := by
    rw [mul_comm,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat]
  rw [loss,he,W,W,Real.rpow_two]
  field_simp
  have hh := mul_le_mul hp' (pow_le_pow_left₀ (by positivity) hq' 2)
    (by positivity) (by positivity)
  linarith

def rel (m L N : ℕ) : MatrixN :=
  fun v t => if m < v ∧ v ≤ N ∧ Reach m v L t then 1 else 0

theorem rel_nn (m L N v t : ℕ) : 0 ≤ rel m L N v t := by
  unfold rel; split <;> norm_num

theorem ctrl_dom {K H : MatrixN} {B : ℝ} (h : Control K C) (hb : 0 ≤ B)
    (hn : ∀ v t, 0 ≤ H v t) (he : ∀ v t, H v t ≤ B*K v t) :
    Control H (B*C) := by
  refine ⟨hn,mul_nonneg hb h.pos,?_⟩
  intro F A hf T
  have hh := h.bound hf T
  refine ⟨fun v => sum_nonneg fun t _ => mul_nonneg (hn ..) (hf.nn _),
    mul_nonneg (mul_nonneg hb h.pos) hf.pos,fun V => ?_⟩
  calc
    _ ≤ ∑ v ∈ Icc 1 V, B * total K T F v := by
      refine sum_le_sum fun v _ => ?_
      rw [total,total,mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he ..) (hf.nn _)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc B C,mul_assoc B]
      exact mul_le_mul_of_nonneg_left (hh.sum V) hb

theorem sparse (ha : 0 < a) (hx : 0 < x) (hx' : x < 1) :
    ∃ C > (0:ℝ), ∀ m L N, 2*L ≤ m → Control (rel m L N) (loss N L a x * C) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (1/a)
  have hk' := (div_le_iff₀ ha).mp hk
  obtain ⟨C,hC,h⟩ := bands ha hx.le hx' k 1
  refine ⟨C,hC,fun m L N hm => ?_⟩
  obtain ⟨K,hh,hk⟩ := h N
  have hn := loss_nn N L a hx
  refine ctrl_dom hh hn (rel_nn m L N) (fun v t => ?_)
  unfold rel
  split
  · rename_i h
    obtain ⟨l,hl⟩ := h.2.2.route
    obtain ⟨q,hq,hq',he⟩ := hk hl h.1 hm h.2.1
    rw [large_one hl] at hq'
    have hv := (hl.small h.1 (by omega)).trans h.2.1
    exact (pay ha hx hk' hl.prod_pos hq hv (hq'.trans hv) L).trans
      (mul_le_mul_of_nonneg_left he hn)
  · exact mul_nonneg hn (hh.nn ..)

end Subsum
