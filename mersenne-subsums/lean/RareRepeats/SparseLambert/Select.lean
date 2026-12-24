module

public import RareRepeats.SparseLambert.Prefix
public import RareRepeats.SparseLambert.Conditions

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset Filter

theorem small_tail (f : ℕ → ℝ) (L δ : ℝ) (hδ : 0 < δ) (d : ℕ) :
    ∃ Z > d, L * ∑' j, f (j+Z) ≤ δ := by
  have h := (tendsto_sum_nat_add f).const_mul L
  rw [mul_zero] at h
  obtain ⟨Z,hZ,h₁⟩ := ((eventually_gt_atTop d).and (h.eventually_lt_const hδ)).exists
  exact ⟨Z,hZ,h₁.le⟩

theorem sample (a : ℕ → ℤ) (b M x Z : ℕ) (hb : 2 ≤ b) (ha : Summable (mass a))
    (hx : x < M) (hZ : 0 < Z) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hz : L * ∑' j, mass a (j+Z) ≤ δ/2)
    (hc : ∀ g : ℕ, 0 < g → g ∣ M → (g:ℝ)*kernel b g x ≤ L) :
    ∃ n : ℕ, n ≡ x [MOD M] ∧
      |series b a n - ∑ e ∈ range Z, term b a n e| ≤ δ := by
  obtain ⟨Y,_,hy⟩ := small_tail (fun j => mass a (j+Z)) (2*M) (δ/2) (by positivity) 0
  let X := (Y+Z).factorial
  have hX : 0 < X := Nat.factorial_pos _
  let F := fun j k => |term b a (x+M*j) (k+Z)|
  let G := fun k => ∑ j ∈ range X, F j k
  have hF : ∀ j ∈ range X, Summable (F j) :=
    fun j _ => ((summable_nat_add_iff Z).mpr (convergence b a hb ha (x+M*j))).abs
  have heq : ∀ k, G k = mass a (k+Z) * ((k+Z : ℕ) *
      ∑ j ∈ range X, kernel b (k+Z) (x+M*j) : ℝ) := by
    intro k
    simp only [G,F,term_abs b a _ _ hb,mul_sum]
  have h₁ : ∑ k ∈ range Y, G k ≤ X * (δ/2) := by
    calc
      _ ≤ ∑ k ∈ range Y, mass a (k+Z) * (X*L) := by
        apply sum_le_sum
        intro k hk
        rw [heq]
        apply mul_le_mul_of_nonneg_left _ (mass_pos ..)
        exact fine b _ M x X hb (by omega) (Nat.dvd_factorial (by omega)
          (Nat.add_le_add_right (mem_range.mp hk).le _)) L
          (hc _ (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_dvd_right ..))
      _ = X * (L * ∑ k ∈ range Y, mass a (k+Z)) := by rw [← sum_mul];ring
      _ ≤ _ := by
        have hs := ((summable_nat_add_iff Z).mpr ha).sum_le_tsum (range Y) (fun i _ => mass_pos a _)
        gcongr
        exact (mul_le_mul_of_nonneg_left hs hL).trans hz
  have hu : ∀ k, G k ≤ mass a (k+Z) * (X*(2*(M:ℝ))) := by
    intro k; rw [heq]
    exact mul_le_mul_of_nonneg_left (crude b _ M x X hb (by omega) hx hX) (mass_pos ..)
  have ht := ((summable_nat_add_iff Z).mpr ha).mul_right ((X:ℝ)*(2*M))
  have hG : Summable G := Summable.of_nonneg_of_le (fun k =>
    sum_nonneg (fun _ _ => abs_nonneg _)) hu ht
  have h₂ : ∑' k, G (k+Y) ≤ X * (δ/2) := by
    calc
      _ ≤ ∑' k, mass a (k+Y+Z) * (X*(2*(M:ℝ))) :=
        ((summable_nat_add_iff Y).mpr hG).tsum_le_tsum (fun k => hu _) ((summable_nat_add_iff Y).mpr ht)
      _ = X * (2*(M:ℝ) * ∑' k, mass a (k+Y+Z)) := by rw [tsum_mul_right];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  have hsum : ∑ j ∈ range X, (∑' k, F j k) ≤ ∑ _j ∈ range X, δ := by
    rw [← Summable.tsum_finsetSum hF,sum_const,card_range,nsmul_eq_mul]
    change ∑' k, G k ≤ _
    rw [← hG.sum_add_tsum_nat_add Y]
    linarith
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hX.ne') hsum
  refine ⟨x+M*j, Nat.add_mul_mod_self_left .., ?_⟩
  rw [series,← (convergence b a hb ha (x+M*j)).sum_add_tsum_nat_add Z,add_sub_cancel_left]
  have h := norm_tsum_le_tsum_norm (f := fun k : ℕ => term b a (x+M*j) (k+Z))
    (by simp only [Real.norm_eq_abs]; exact ((summable_nat_add_iff Z).mpr
       (convergence b a hb ha (x+M*j))).abs)
  simp only [Real.norm_eq_abs] at h
  exact h.trans hj

end SparseLambert
