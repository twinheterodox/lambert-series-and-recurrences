module
public import Carries.ExceptionsMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
variable {A : Set ℕ} {p J n M X m : ℕ} {z : ℤ}

def allowance (p J : ℕ) := p*(q J + qRest J)

lemma allow_nn (p J) : 0 ≤ allowance p J :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (q_pos _).le (tsum_nonneg fun _ => (q_pos _).le))

lemma test_point (hp : ∀ d ∈ A, 0 < d) (hz : (p:ℝ)*x A = z)
    (hl : J ≤ M) (hb : ∀ m ≥ M, cutError m ≤ q J) (n : ℕ) (hm : m ≤ X) :
    testRadius A p J n m ≤ allowance p J + flags (fun _ => late A n) 0 J m +
      flags (rare A) J X m + early M m := by
  have hh : testRadius A p J n m ≤ 1 := rho_one _
  have ha := allow_nn p J
  have hh' := flags_nn (fun _ => late A n) 0 J m
  have ht := flags_nn (rare A) J X m
  have he := early_nn M m
  by_cases h : m ≤ M
  · rw [early,ite_eq_left h]; linarith
  by_cases hi : flags (fun _ => late A n) 0 J m < 1
  · by_cases hs : flags (rare A) J X m < 1
    · apply le_trans _ (show allowance p J ≤ _ from
        ((le_add_of_nonneg_right hh').trans (le_add_of_nonneg_right ht)).trans
          (le_add_of_nonneg_right he))
      apply good_cut hp hz (by omega) (hb m (by omega))
      · intro i hy
        exact flags_low hi i hy (by omega)
      intro i hij him
      have hh'' := flags_low hs (i-J) (by omega) (by omega)
      rw [Nat.sub_add_cancel hij] at hh''
      exact hh''
    linarith
  linarith

lemma Moderate.test_bound (ha : Moderate A) (hp : ∀ d ∈ A, 0 < d)
    (hz : (p:ℝ)*x A = z) (J n : ℕ) :
    (∫ u, testRadius A p J n u ∂μ) ≤ allowance p J + 68*(J*μ.real (late A n)) +
      68*rareRest A J := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (cutError_zero.eventually (ge_mem_nhds (q_pos J)))
  let M := max J K
  have hM : J ≤ M := le_max_left _ _
  have hh : ∀ m ≥ M, cutError m ≤ q J := fun m hm => hK m ((le_max_right _ _).trans hm)
  apply transfer_mean (Nat.factorial_pos _) (test_cyl _ _ _ _) (fun _ => rho_nonneg _)
    (fun _ => rho_one _) (M := H M)
  intro X hx
  apply le_trans (b := weighted X (fun m => allowance p J + flags (fun _ => late A n) 0 J m +
    flags (rare A) J X m + early M m))
  · exact sum_le_sum fun _ hm => mul_le_mul_of_nonneg_left
      (test_point hp hz hM hh n (mem_Icc.mp hm).2) (by positivity)
  rw [w_add,w_add,w_add,w_const,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add le_rfl (mean_late _ _ hx _))
    (ha.mean_rare hx _)) (mean_early X M)

end Carries
