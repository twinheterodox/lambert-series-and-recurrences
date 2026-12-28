module
public import Carries.Dyadic

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {P m j t N : ℕ} {w : ℕ → ℝ}

def stream (P : ℕ) (w : ℕ → ℝ) (i : ℕ) := if P ∣ i+1 then w (i/P) else 0

theorem q_budget {s : Finset ℕ} (f : ℕ → ℕ) (hf : Set.InjOn f ↑s) :
    ∑ i ∈ s, q (f i) ≤ 2 := by
  rw [← sum_image hf,← q_sum.tsum_eq]
  exact q_sum.summable.sum_le_tsum _ (fun _ _ => (q_pos _).le)

theorem before {n : ℕ} (h : n ≤ m) (z : ℕ) :
    Int.fract (2^m * (q n * (z:ℝ))) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm ((2:ℝ)^n),mul_assoc,← mul_assoc ((2:ℝ)^n),q_cancel,one_mul]
  simpa using Int.fract_natCast (R := ℝ) ((2:ℕ)^j*z)

theorem after (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 2^P) (ht : t = m+j)
    {i : ℕ} (hi : t+P ≤ i+1) :
    Int.fract (2^m*(q (i+1)*stream P w i)) ≤ q j * q (i+1-(t+P)) := by
  have hp : 0 ≤ stream P w i ∧ stream P w i ≤ 2^P := by
    unfold stream; split
    · exact hw _
    exact ⟨le_rfl,by positivity⟩
  refine (fract_le (mul_nonneg (by positivity) (mul_nonneg (q_pos _).le hp.1))).trans ?_
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2 (q_pos _).le)
    (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
  have he : q (i+1) = q (m+(j+P+(i+1-(t+P)))) := congrArg q (by omega)
  rw [he, ← mul_assoc, q_shift,q_add,q_add]
  linear_combination q j*q (i+1-(t+P))*q_cancel P

theorem offset_cost (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 2^P)
    (hz : ∀ v, ∃ z : ℕ, w v = z) (ht : t = m+j) (hd : P ∣ t)
    (hj : j ≤ P) {s : Finset ℕ} (he : ∀ i ∈ s, i+1 ≠ t) :
    ∑ i ∈ s, Int.fract (2^m * (q (i+1)*stream P w i)) ≤ 2*q j := by
  let u := s.filter (fun i => t+P ≤ i+1)
  have h0 (i) (hi : i ∈ s) (hu : i ∉ u) :
      Int.fract (2^m * (q (i+1)*stream P w i)) = 0 := by
    have h1 : i+1 < t+P := lt_of_not_ge fun e => hu (mem_filter.mpr ⟨hi,e⟩)
    unfold stream
    split
    · rename_i h
      obtain ⟨z,hz'⟩ := hz (i/P)
      rw [hz']
      apply before
      have h2 := he i hi
      rcases lt_or_gt_of_ne h2 with h'|h'
      · have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt h') (Nat.dvd_sub hd h)
        omega
      have h3 := Nat.le_of_dvd (Nat.sub_pos_of_lt h') (Nat.dvd_sub h hd)
      omega
    simp
  rw [← sum_subset (show u ⊆ s from filter_subset _ _) h0]
  apply (sum_le_sum (s := u) (fun i hi => after hw ht (mem_filter.mp hi).2)).trans
  rw [← mul_sum,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (q_pos _).le
  apply q_budget (fun i => i+1-(t+P))
  intro a ha b hb h
  have := (mem_filter.mp ha).2
  have := (mem_filter.mp hb).2
  change a+1-(t+P) = b+1-(t+P) at h
  omega

theorem at_next (hp : 0 < P) (v : ℕ) :
    ((v+1)*P-1)/P = v := by
  rw [Nat.succ_mul, Nat.add_sub_assoc hp, Nat.mul_comm v P,
    Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega),Nat.add_zero]

theorem stream_cost (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 2^P)
    (hz : ∀ v, ∃ z : ℕ, w v = z) {v : ℕ} (ht : (v+1)*P = m+j) (hj : 0 < j)
    (hu : j ≤ P) (hn : m+j ≤ N) (b : ℝ) :
    Int.fract (b + 2^m*truncVal (stream P w) N) ≤
      Int.fract (b + q j*w v) + 2*q j := by
  let t := (v+1)*P
  have h : t-1+1 = t := by change (v+1)*P-1+1 = _; unfold t; omega
  have he : t-1 ∈ range N := mem_range.mpr (by unfold t; omega)
  have hd : P ∣ t := dvd_mul_left _ _
  have heq : 2^m * (q (t-1+1)*stream P w (t-1)) = q j*w v := by
    rw [stream,h,ite_eq_left hd, at_next (hj.trans_le hu),← mul_assoc,show t = m+j from ht,q_shift]
  rw [truncVal, mul_sum, ← add_sum_erase _ _ he, heq, ← add_assoc]
  apply (Int.fract_add_le _ _).trans
  apply add_le_add le_rfl
  refine (fract_sum _ _).trans (offset_cost hw hz ht hd hu ?_)
  intro i hi he'
  exact (mem_erase.mp hi).1 (by omega)

end Carries
