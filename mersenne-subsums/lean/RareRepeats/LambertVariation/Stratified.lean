module

public import RareRepeats.LambertVariation.Layers

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {A : Rules} {S : Finset ℕ} {t : ℝ} {m : ℕ}

theorem combined_loss (hm : 0 < m) :
    6*exp (-16*(m:ℝ))+3*exp (-8*(↑(2*m:ℕ):ℝ)) ≤ exp (-8*m) := by
  push_cast
  rw [show (-8:ℝ)*(2*m)= -16*m by ring,show (-16:ℝ)*m= -8*m+ -8*m by ring,exp_add]
  have h := exp_small hm
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos (-8*m)).le]

theorem combined_cost (hm : 0 < m) (ht : (1:ℝ)/2 ≤ t) :
    3*(exp (1536*m*t)*exp (4096*(↑(2*m:ℕ):ℝ)*(t/4))) ≤ exp (4096*m*t) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  push_cast
  nlinarith

theorem stratified_aux (k : ℕ) (h : Legal A S m t) (hm : 0 < m)
    (ht : 1/8 ≤ t) (hk : 4*t ≤ k) :
    mass A S ≤ 128*m*√t - 32*m ∧
    Nonempty (Bounds A S (exp (4096*m*t)) (exp (-8*m)*vol A S)) := by
  induction k generalizing S t m with
  | zero => simp only [Nat.cast_zero] at hk; linarith
  | succ k ih =>
    by_cases ht' : log 2 ≤ t
    · have ht0 := log_two_lower.trans ht'
      let T := S.filter fun p : ℕ => log p ≤ t/4
      let U := S.filter fun p : ℕ => ¬log p ≤ t/4
      have hh : U ∪ T = S := by rw [union_comm]; exact filter_union_filter_not_eq ..
      have hd : Disjoint U T := disjoint_left.mpr fun _ hu ht => (mem_filter.mp hu).2 (mem_filter.mp ht).2
      have hu : Legal A U m t := h.sub (filter_subset ..)
      have hs : ∀ p ∈ U, t/4 < log p := fun _ hp => lt_of_not_ge (mem_filter.mp hp).2
      have hm2 : 0 < 2*m := by positivity
      obtain ⟨ha,⟨H⟩⟩ := ih h.next hm2 (by linarith) (by push_cast at hk;linarith)
      obtain ⟨G⟩ := hu.layer ht' hs
      constructor
      · rw [← hh,mass,sum_union hd]
        have hb := hu.mass_le (by linarith) hs
        rw [sqrt_div (by linarith),show √(4:ℝ) = 2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]] at ha
        push_cast at ha
        unfold mass at hb ha
        linarith
      · rw [← hh]
        obtain ⟨F⟩ := G.combine H hd hu.fit h.next.fit (exp_pos _).le (exp_pos _).le
          (exp_pos _).le (exp_pos _).le ((exp_small hm2).trans (by norm_num))
        apply F.relax (combined_cost hm ht0)
        rw [hh]
        exact mul_le_mul_of_nonneg_right (combined_loss hm) h.fit.vol_pos.le
    · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
        ht' ((log_le_log (by norm_num : (0:ℝ)<2)
          (by exact_mod_cast (h.fit.primes _ hp).two_le : (2:ℝ) ≤ p)).trans (h.size p hp))
      subst S
      have ht0 : 0 < t := by linarith
      constructor
      · simp only [mass,sum_empty]
        have hs : 1/4 ≤ √t := (le_sqrt (by norm_num) ht0.le).mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]
      · have hc := (Cert.one ∅).weaken (Subset.refl ∅)
          (show (1:ℝ) ≤ exp (4096*m*t) from one_le_exp_iff.mpr (by positivity))
        refine ⟨⟨1,1,1,1,?_,?_,hc,hc,?_,?_⟩⟩ <;> simp [allow,vol] <;> positivity

theorem stratified (h : Legal A S 1 t) (ht : 1 ≤ t) :
    exp (-256 * √t) ≤ vol A S ∧
    Nonempty (Bounds A S (exp (4096*t)) (vol A S / 16)) := by
  obtain ⟨ha,⟨H⟩⟩ := stratified_aux _ h (by decide) (by linarith) (Nat.le_ceil (4*t))
  have hs := exp_small (by decide : 0 < 1)
  simp only [Nat.cast_one,mul_one] at ha hs H
  exact ⟨(exp_le_exp.mpr (by linarith)).trans h.fit.floor,
    H.relax le_rfl ((mul_le_mul_of_nonneg_right hs h.fit.vol_pos.le).trans_eq (by ring))⟩

end LambertVariation.Sieve
