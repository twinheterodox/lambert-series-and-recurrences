module
public import Carries.Read

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

variable {f g : ℕ → ℝ} {P X Y M : ℕ} {ε : ℝ}

theorem expand_mean (hx : 0 < X) (hxy : X ≤ Y) (hy : Y ≤ 3*X)
    (hf : ∀ m, 0 ≤ f m) : mean X f ≤ 3*mean Y f := by
  have hp := hx.trans_le hxy
  have hs := sum_le_sum_of_subset_of_nonneg (range_mono hxy) (fun m _ _ => hf m)
  rw [mean,mean,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (∑ m ∈ range Y, f m) * (3 * (X:ℝ)) := by
      exact mul_le_mul hs (by exact_mod_cast hy) (by positivity) (sum_nonneg fun i _ => hf i)
    _ = _ := by ring

def penalty (P : ℕ) (f : ℕ → ℝ) (m : ℕ) := f (m/P) + 3 * q (distNext P m)

theorem penalty_sum (hp : 0 < P) (v : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ range P, penalty P f (v*P+u) ≤ P*f v + 6 := by
  have he (u : ℕ) (hu : u ∈ range P) :
      penalty P f (v*P+u) = f v + 3*q (P-u) := by
    have hn := mem_range.mp hu
    rw [penalty,distNext,Nat.mul_comm v,Nat.mul_add_div hp,Nat.div_eq_of_lt hn,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hn]
  rw [sum_congr rfl he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have hq : ∑ i ∈ range P, q (P-i) ≤ 2 := by
    apply q_budget (fun i => P-i)
    intro i hi j hj hij
    change P-i = P-j at hij
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  linarith

theorem penalty_mean (hp : 0 < P) (hx : 0 < X) (hl : X ≤ M*P) (hu : M*P ≤ 3*X)
    (hn : ∀ m, 0 ≤ f m) (hf : mean M f ≤ ε) :
    mean X (penalty P f) ≤ 3*(ε+6/P) := by
  have hmp := hx.trans_le hl
  have hm := Nat.pos_of_mul_pos_right hmp
  have h0 (m) : 0 ≤ penalty P f m :=
    add_nonneg (hn _) (mul_nonneg (by norm_num) (q_pos _).le)
  apply (expand_mean hx hl hu h0).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mean,sum_blocks]
  have hs := sum_le_sum (s := range M) (fun v _ => penalty_sum hp v f)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hs
  apply (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ ((M*P:ℕ):ℝ))).trans
  apply le_trans _ (add_le_add hf (le_refl (6/(P:ℝ))))
  rw [mean,Nat.cast_mul]
  exact le_of_eq (by field_simp)

theorem small_sample (hp : 0 < P) (hx : 0 < X) (hu : P ≤ 2*X)
    (hn : ∀ m, 0 ≤ f m) (hf : ∀ M, 0 < M → mean M f ≤ ε) :
    mean X (penalty P f) ≤ 3*(ε+6/P) := by
  apply penalty_mean hp hx _ _ hn (hf (X/P+1) (Nat.succ_pos _))
  · have := Nat.div_add_mod X P
    rw [Nat.mul_comm P] at this
    have := Nat.mod_lt X hp
    rw [Nat.succ_mul]; omega
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self X P
  omega

end Carries
