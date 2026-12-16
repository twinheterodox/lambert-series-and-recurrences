module

public import PrimeWords.Budget

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


open Filter Topology

theorem ratio {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (z n : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    let T := (b:ℝ)^(4*n)
    T^(d-1)+12^(d*n+z)*p ≤ (1+12^z*p)*(3/4)^n*T^d := by
  intro T
  have h : (12:ℝ) ≤ 3/4*(b:ℝ)^4 := by
    have := pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ b by exact_mod_cast hb) 4
    linarith
  have h₁ : (1:ℝ) ≤ (3/4)^n*T := by
    unfold T
    rw [pow_mul,← mul_pow]
    exact one_le_pow₀ (by linarith)
  have h₂ : (12:ℝ)^(d*n) ≤ (3/4)^n*T^d := by
    have hm := pow_le_pow_left₀ (by norm_num) h (d*n)
    rw [mul_pow] at hm
    have he : ((b:ℝ)^4)^(d*n) = T^d := by
      unfold T
      rw [← pow_mul,← pow_mul,show 4*(d*n) = 4*n*d by ring]
    rw [he] at hm
    apply hm.trans
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left n hd))
      (by unfold T;positivity)
  have h₃ : T^(d-1) ≤ (3/4)^n*T^d := by
    calc
      _ ≤ ((3/4)^n*T)*T^(d-1) := le_mul_of_one_le_left (by unfold T;positivity) h₁
      _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hd]
  rw [pow_add]
  refine (add_le_add h₃ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (show (0:ℝ) ≤ 12^z by positivity)) hp)).trans ?_
  exact le_of_eq (by ring)

theorem scaling {b d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (W C R z : ℕ) :
    ∃ (g t : ℕ) (E : ℝ), 0 < t ∧ b^(4*g+1) = b^(4*z+1)*t^d ∧
      (2:ℝ)^d*E < (t:ℝ)^d ∧
      2*(budget W C (4*g) d R:ℝ)*((t:ℝ)^(d-1)+↑(12^g:ℕ)*price (d+R)) ≤ E := by
  let D := d+R
  let L := span (4*(d+z)) d R
  let P := price D
  have hp : 0 ≤ P := price_nn D
  let F := (2:ℝ)^d*2*(W+C:ℕ)*L^D*(1+12^z*P)
  have hl : Tendsto (fun n : ℕ => F*((n:ℝ)^D*(3/4)^n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one D
      (r:=3/4) (by norm_num) (by norm_num)).const_mul F
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_order.mp hl).2 1 zero_lt_one)).exists
  let g := d*n+z
  let t := b^(4*n)
  have ht : 0 < t := by unfold t;positivity
  refine ⟨g,t,_,ht,?_,?_,le_rfl⟩
  · unfold g t
    rw [← pow_mul,← pow_add,show 4*(d*n+z)+1 = 4*z+1+4*n*d by ring]
  have hs : span (4*g) d R ≤ L*n := by
    unfold span L g span
    nlinarith
  have hc : (budget W C (4*g) d R:ℝ) ≤ ((W+C:ℕ):ℝ)*(L*n:ℕ)^D := by
    exact_mod_cast Nat.mul_le_mul_left (W+C) (Nat.pow_le_pow_left hs D)
  have hr : (t:ℝ)^(d-1)+↑(12^g:ℕ)*price (d+R) ≤ (1+12^z*P)*(3/4)^n*(t:ℝ)^d := by
    unfold g t
    push_cast
    exact ratio hb hd z n P hp
  have hh := mul_lt_mul_of_pos_right he (show 0 < (t:ℝ)^d by positivity)
  rw [one_mul] at hh
  apply lt_of_le_of_lt _ hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
    hr (by have := price_nn (d+R);positivity) (by positivity)) (by positivity : (0:ℝ) ≤ 2^d)).trans ?_
  unfold F
  push_cast
  exact le_of_eq (by ring)

end PrimeWords
