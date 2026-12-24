module

public import RareRepeats.LambertVariation.Thin

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

variable {j v : ℕ}

theorem multiple (D : Sample) (hj : 0 < j) (hu : j ≤ D.R) (hv : 0 < v) :
    (∑ n ∈ D.pool, mark (v ∣ n+j)) ≤ 2*(D.R:ℝ)/v := by
  rw [count_mark]
  have h : (D.pool.filter (fun n => v ∣ n+j)).card ≤ (Icc 1 (2*D.R/v)).card := by
    refine card_le_card_of_injOn (fun n => (n+j)/v) ?_ ?_
    · intro n hn
      obtain ⟨hm,hd⟩ := mem_filter.mp hn
      have h1 := Nat.le_of_dvd (show 0 < n+j by omega) hd
      have h2 := (D.mem.mp hm).1
      exact mem_Icc.mpr ⟨Nat.div_pos h1 hv,Nat.div_le_div_right (by omega)⟩
    · intro n hn m hm he
      change (n+j)/v = (m+j)/v at he
      have e := congrArg (· * v) he
      rw [Nat.div_mul_cancel (mem_filter.mp hn).2,Nat.div_mul_cancel (mem_filter.mp hm).2] at e
      omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right v h).trans (Nat.div_mul_le_self _ _)

theorem band {B : ℝ → Finset ℕ} {a b : ℝ} (hab : b < a)
    (hb : ∀ᶠ t : ℝ in atTop, ((B t).card:ℝ) ≤ exp (b*t)) (hj : 0 < j) :
    Thin (fun t n => ∃ v : ℕ, v ∈ B t ∧ exp (a*t) ≤ v ∧ v ∣ n+j) := by
  refine Thin.power (sub_pos.mpr hab) 2 ?_
  filter_upwards [hb,shrink (by norm_num : (0:ℝ) < 65536) j] with t ht h D _ hr
  let I := (B t).filter fun v : ℕ => exp (a*t) ≤ v
  have h1 : j ≤ D.R := by rw [hr];exact_mod_cast h.trans (length_lb t)
  have h2 : (I.card:ℝ) ≤ exp (b*t) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans ht
  let m (n : ℕ) (v : ℕ) := mark (v ∣ n+j)
  have h3 (n : ℕ) :
      mark (∃ v : ℕ, v ∈ B t ∧ exp (a*t) ≤ v ∧ v ∣ n+j) ≤ ∑ v ∈ I, m n v := by
    by_cases hs : ∃ v : ℕ, v ∈ B t ∧ exp (a*t) ≤ v ∧ v ∣ n+j
    · obtain ⟨v,hv,hv',hd⟩ := hs
      exact (mark_le (fun _ => hd)).trans
        (single_le_sum (f:=m n) (fun _ _ => mark_nn _) (mem_filter.mpr ⟨hv,hv'⟩))
    rw [mark_no hs]
    exact sum_nonneg fun _ _ => mark_nn _
  refine (sum_le_sum (s:=D.pool) (fun n _ => h3 n)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ I, 2*(D.R:ℝ)/exp (a*t) := by
      refine sum_le_sum ?_
      intro v hv
      have h4 : exp (a*t) ≤ v := (mem_filter.mp hv).2
      exact (multiple D hj h1 (by exact_mod_cast (exp_pos _).trans_le h4 :
        0 < v)).trans (div_le_div_of_nonneg_left (by positivity) (exp_pos _) h4)
    _ ≤ exp (b*t)*(2*(D.R:ℝ)/exp (a*t)) := by rw [sum_const,nsmul_eq_mul];gcongr
    _ = _ := by rw [show -(a-b)*t=b*t-a*t by ring,exp_sub];ring

end LambertVariation.Cube
