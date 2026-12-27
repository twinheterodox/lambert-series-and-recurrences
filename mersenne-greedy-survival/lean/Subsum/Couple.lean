module
public import Subsum.Box
public import Subsum.Basic

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {S : Finset ℕ} {q m : ℕ}

def band (m : ℕ) : ℕ := 2^(6*m)

theorem band_cost (hm : 4 ≤ m) (hs : #S ≤ m) :
    (#S:ℝ)*4 < u (m+1)^2 * band m := by
  have he : u (m+1)^2 * band m = (2:ℝ)^(4*m-2) := by
    simp only [u,band,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul]
    rw [show 6*m = (m+1)*2+(4*m-2) by omega,pow_add _ ((m+1)*2)]
    field_simp
  rw [he]
  have hx := Nat.lt_two_pow_self (n:=m)
  have hn : #S * 4 < 2^(4*m-2) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m+2 ≤ 4*m-2))
    rw [pow_add]
    omega
  exact_mod_cast hn

theorem coupled (hm : 4 ≤ m) (hs : #S ≤ m) (hq : 0 < q)
    (he : separate (box S (band m)) q) (x : ℝ) :
    ∃ j ∈ range q, ∀ i ∈ S, ∃ z : ℤ,
      |(freq i:ℝ) * (j/q-x) - z| ≤ u (m+1) := by
  let A := box S (band m)
  let g (j : ℕ) := ‖amp A (j/q-x)‖^2
  let f (i j : ℕ) := ‖wave (freq i*(j/q-x))-1‖^2
  have hb : (0:ℝ) < band m := by unfold band; positivity
  have ha : (0:ℝ) < #A := by exact_mod_cast box_pos S (Nat.cast_pos.mp hb)
  have hq' : (0:ℝ) < q := by positivity
  have hi (i : ℕ) (h : i ∈ S) :
      ∑ j ∈ range q, f i j * g j ≤ 4 * (#A:ℝ) * q / band m := by
    refine (energy_diff hq he x (freq i)).trans ?_
    have hc : (#(edge A (freq i)):ℝ) * band m ≤ #A := by exact_mod_cast edge_cost (band m) h
    rw [le_div_iff₀ hb]
    change 4 * #(edge A (freq i)) * (q:ℝ) * band m ≤ _
    rw [mul_right_comm _ (q:ℝ),mul_assoc 4]
    gcongr
  have ht : ∑ j ∈ range q, (∑ i ∈ S, f i j)*g j < ∑ j ∈ range q, u (m+1)^2*g j := by
    simp_rw [sum_mul]
    rw [sum_comm,← mul_sum]
    refine lt_of_le_of_lt (sum_le_sum hi) ?_
    have hg : ∑ j ∈ range q, g j = (#A:ℝ) * q := energy hq he x
    rw [hg,sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ hb]
    convert mul_lt_mul_of_pos_right (band_cost hm hs) (mul_pos ha hq') using 1 <;> ring
  obtain ⟨j,hj,h⟩ := exists_lt_of_sum_lt ht
  have hd := lt_of_mul_lt_mul_right h (sq_nonneg _)
  refine ⟨j,hj,fun i hh => ⟨round _,(wave_small _).trans ?_⟩⟩
  have hl := lt_of_le_of_lt (single_le_sum (f:=fun i => f i j) (fun i _ => sq_nonneg _) hh) hd
  exact (lt_of_pow_lt_pow_left₀ 2 (up _).le hl).le

theorem match_grid (hm : 4 ≤ m) (hs : #S ≤ m) (h₁ : 1 ∈ S) (hq : 0 < q)
    (he : separate (box S (band m)) q) (x : ℝ) :
    ∃ j : ℤ, |(j:ℝ)/q-x| ≤ u (m+1) ∧
      ∀ i ∈ S, ∃ z : ℤ, |(freq i:ℝ) * (j/q-x) - z| ≤ u (m+1) := by
  obtain ⟨j,_,hj⟩ := coupled hm hs hq he x
  obtain ⟨r,hr⟩ := hj 1 h₁
  simp [freq] at hr
  refine ⟨(j:ℤ)-q*r,?_,fun i hi => ?_⟩
  · push_cast
    rw [sub_div,mul_div_cancel_left₀ _ (by positivity),sub_right_comm]
    exact hr
  · obtain ⟨t,ht⟩ := hj i hi
    refine ⟨t-freq i*r,?_⟩
    push_cast
    rw [sub_div,mul_div_cancel_left₀ _ (by positivity)]
    convert ht using 2
    ring

end Subsum
