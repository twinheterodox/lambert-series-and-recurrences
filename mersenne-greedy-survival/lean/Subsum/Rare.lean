module
public import Subsum.Weights

@[expose] public section

noncomputable section
namespace Subsum
open Finset

def decay (s : ℕ) : ℝ := (3/4:ℝ)^s
theorem decay_pos (s : ℕ) : 0 < decay s := by unfold decay; positivity

theorem decay_sum (s : ℕ) :
    ∑ j ∈ range (s+1), decay (s-j) * u (j+1) ≤ 2 * decay s := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have ht := (h.summable.sum_le_tsum (range (s+1)) (fun j _ => by positivity)).trans_eq
    h.tsum_eq
  have he (j) (hj : j ∈ range (s+1)) :
      decay (s-j) * u (j+1) = decay s / 2 * (2/3:ℝ)^j := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hp : decay s = decay (s-j) * decay j := by
      rw [decay,decay,decay,← pow_add,Nat.sub_add_cancel hj']
    rw [hp,show decay j = (3/4:ℝ)^j from rfl,u,pow_succ,div_pow,div_pow]
    field_simp
    rw [← pow_right_comm,show (2:ℝ)^2=4 by norm_num]
  rw [sum_congr rfl he,← mul_sum]
  norm_num at ht
  nlinarith [decay_pos s]

variable {α : Type*} {S : Finset α} {m X L v s : ℕ} {f : α → ℕ → ℝ}

def clean (S : Finset α) (f : α → ℕ → ℝ) (m L v s : ℕ) : Prop :=
  ∀ i r, r ≤ s → (∀ t, Reach m i r t → Reach m v s t) → Fresh S f m L i r

theorem rare (h : clean S f m L v s) (hv : m < v) (hm : 5*L ≤ m) (hl : s ≤ L) (X : ℕ) :
    numBad S f m X L v s ≤ ((#S:ℝ) * (128*(X+2:ℝ))) * (v:ℝ)^18 * decay s := by
  let C := ((#S:ℝ) * (128*(X+2:ℝ)))
  have hC : 0 ≤ C := by unfold C; positivity
  induction v using Nat.strong_induction_on generalizing s with
  | ind v ih =>
    have hf := fresh_bound (h v s le_rfl (fun _ hr => hr)) X (by omega) hl
    have he : cost m v s (numBad S f m X L) ≤ (C * (v:ℝ)^18/512) * (2*decay s) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay_sum s) (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (up _).le
      have hb (i) (hi : i ∈ kids m v j) :
          numBad S f m X L i (s-j) ≤ C * (i:ℝ)^18 * decay (s-j) :=
        ih i (child hi).2.1 (fun a r hr ha => h a r (by omega) fun b hb => .via hj' hi (ha b hb))
          (child hi).1 (by omega)
      refine (sum_le_sum hb).trans ?_
      rw [← sum_mul,← mul_sum,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (child_weight (by omega)) hC)
        (decay_pos _).le
    have hu : u s ≤ decay s := by
      rw [u,decay,← one_pow (M:=ℝ) s,← div_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h₀ : (#S:ℝ) * ((32*(X+2:ℝ)+8)*u s) ≤ C/2 * (v:ℝ)^18 * decay s := by
      rw [← mul_assoc]
      apply mul_le_mul _ hu (up _).le (by positivity)
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by exact_mod_cast (show 1 ≤ v by omega))))
      unfold C
      nlinarith [show (0:ℝ) ≤ #S * (X:ℝ) by positivity]
    change _ ≤ C * (v:ℝ)^18 * decay s
    linarith [mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ (v:ℝ)^18)) (decay_pos s).le]

end Subsum
