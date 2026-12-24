module

public import RareRepeats.SparseLambert.Residual
public import RareRepeats.SparseLambert.Grid

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem sign_bound (P : Finset ℕ) (y : Finset ℕ → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (h : ∀ I ⊆ P, |y I| * A ≤ B) :
    |∑ I ∈ P.powerset, (sign I : ℝ)*y I| * A ≤ (2:ℝ)^P.card * B := by
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hA)
  rw [sum_mul]
  calc
    _ ≤ ∑ _I ∈ P.powerset, B := by
      apply sum_le_sum
      intro I hi
      simpa [abs_mul,sign,abs_pow] using h I (mem_powerset.mp hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset];push_cast;rfl

theorem detection (b Q d : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a))
    (hg : Grid Q (series b a 0)) (hd : 1 < d) (h₀ : 2^20 ≤ d.sqrt)
    (hl : 16*256^256 < d) :
    ∃ h : ℕ, 0 < h ∧ h < d ∧ d^3 ≤ b^h ∧ ∃ D : ℝ, Grid Q D ∧
      |D - term b a (d-h) d| * ((b:ℝ)^h * d^3) ≤ d * (1+2 * ∑' j, mass a j) := by
  let h := 3*(Nat.log 2 d+1)
  have hp : 0 < d := by omega
  obtain ⟨hh,ht⟩ := offset b d hb hp h₀
  have hhd : h < d := hh.trans_lt (Nat.sqrt_lt_self hd)
  have hpos : 0 < h := by unfold h;omega
  let A := (b:ℝ)^h*d^3
  let S := ∑' j, mass a j
  have hS : 0 ≤ S := tsum_nonneg (mass_pos a)
  have hA : 0 < A := by unfold A;positivity
  obtain ⟨s,hs,hc,hw⟩ := avoid d _ hp (choices_exist d hl)
  obtain ⟨L,hL,hbnd⟩ := uniform b d hb hp h₀
  obtain ⟨Z,hZ,hz⟩ := small_tail (mass a) L (1/A/2) (by positivity) d
  let P := d.primeFactors
  have hall : ∀ I ⊆ P, ∃ n, Fits Z.factorial (corner (d-h) d s I) n ∧
      |series b a n - ∑ e ∈ range Z, term b a n e| ≤ 1/A := by
    intro I hi
    obtain ⟨x,hx,hf⟩ := simultaneous Z.factorial (Nat.factorial_pos _) (corner (d-h) d s I)
    obtain ⟨n,hn,he⟩ := sample a b _ x Z hb ha hx (by omega) (1/A) L (by positivity) hL hz
      (fun g hg' hgm => hbnd g x _ s I hi hg' (Nat.sub_le ..) (fit_down hf hgm))
    exact ⟨n, fit_eq hf hn, he⟩
  choose! N hn herr using hall
  let D := ∑ I ∈ P.powerset, (sign I : ℝ) * series b a (N I)
  let F := ∑ I ∈ P.powerset, (sign I : ℝ) * ∑ e ∈ range Z, term b a (N I) e
  refine ⟨h,hpos,hhd,ht,D,grid_sum Q _ sign _ (fun I => grid_nat b Q a hb ha hg (N I)),?_⟩
  have h₁ : |D-F| * A ≤ (2:ℝ)^P.card * 1 := by
    unfold D F
    rw [← sum_sub_distrib]
    simp only [← mul_sub]
    exact sign_bound P _ _ _ hA.le (fun I hi => (le_div_iff₀ hA).mp (herr I hi))
  have heq : term b a (N ∅) d = term b a (d-h) d := by
    unfold term kernel
    rw [empty_residue _ _ _ _ _ (fit_down (hn _ (empty_subset _)) (Nat.dvd_factorial hp hZ.le))
      (by omega),Nat.mod_eq_of_lt (by omega : d-h<d)]
  have h₂ : |F-term b a (d-h) d| * A ≤ (2:ℝ)^P.card * (2*S) := by
    unfold F P
    rw [← heq, prefix_identity a b d h s Z N hp hZ hn]
    apply sign_bound _ _ _ _ hA.le
    intro I hi
    apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hA.le)
    rw [sum_mul]
    calc
      _ ≤ ∑ e ∈ range Z, 2 * mass a e := by
        apply sum_le_sum
        intro e he
        by_cases hzero : e = 0
        · simp [remainder,hzero,term,kernel_zero,mass]
        exact residual_bound a b d h s (N I) e I hb hd h₀ rfl hs hc hi (hw I hi)
          (fit_down (hn I hi) (Nat.dvd_factorial (by omega) (mem_range.mp he).le))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ (fun i _ => mass_pos a _)) (by norm_num)
  have hcnt : (2:ℝ)^P.card ≤ d := by exact_mod_cast count d hp
  calc
    _ ≤ (|D-F| + |F-term b a (d-h) d|) * A :=
      mul_le_mul_of_nonneg_right (abs_sub_le ..) hA.le
    _ ≤ (2:ℝ)^P.card * (1+2*S) := by rw [add_mul,mul_add];exact add_le_add h₁ h₂
    _ ≤ _ := mul_le_mul_of_nonneg_right hcnt (by positivity : 0 ≤ 1+2*S)

end SparseLambert
