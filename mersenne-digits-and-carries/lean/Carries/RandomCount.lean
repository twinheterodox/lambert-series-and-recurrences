module
public import Carries.Sparse

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

def N (s : Finset ℕ) (u : Cut) := ∑ d ∈ s, digit {v | Hits d v} u
def Size (s : Finset ℕ) (L : ℕ) := ∀ d ∈ s, d ∣ L
variable {s t : Finset ℕ} {L : ℕ}

lemma Size.pos (hs : Size s L) (hl : 0 < L) : Positive s :=
  fun _ hd => Nat.pos_of_dvd_of_pos (hs _ hd) hl

lemma Size.mono (hs : Size s L) (h : t ⊆ s) : Size t L := fun d hd => hs d (h hd)

lemma Size.mul {M : ℕ} (hs : Size s L) (h : L ∣ M) : Size s M :=
  fun _ hd => (hs _ hd).trans h

lemma size_span (s) : Size s (span s) := fun _ hd => dvd_prod_of_mem id hd

lemma Size.cyl (hs : Size s L) (hl : 0 < L) : Cyl L (N s) := by
  intro u v he
  exact sum_congr rfl fun d hd => (hits_cyl d).digit (he.mono hl (hs _ hd))

lemma sample_integral {f : Cut → ℝ} (hf : Cyl L f) (hl : 0 < L) :
    ∫ u, f u ∂μ = mean L (fun i => f (↑(i+1:ℕ))) := by
  rw [← integral_add_right_eq_self f (1:Cut),(hf.shift 1).integral hl]
  simp only [Nat.cast_add,Nat.cast_one]

lemma N_nat (hs : Positive s) (m : ℕ) : N s m = atPos s m := by
  apply sum_congr rfl
  intro d hd
  simp only [digit,Set.mem_ofPred_eq,hits_nat (hs d hd)]

lemma N_nonneg (s u) : 0 ≤ N s u := sum_nonneg fun _ _ => (digit_bound _ _).1

lemma N_integrable (s) : Integrable (N s) μ :=
  integrable_finsetSum _ fun _ _ => integrable_digit (hits_meas _)

lemma N_expect (hs : Positive s) : ∫ u, N s u ∂μ = mass s := by
  rw [sample_integral ((size_span s).cyl hs.span_pos) hs.span_pos]
  simp only [N_nat hs]
  exact count_mean_eq hs.span_pos (size_span s)

lemma N_select (s : Finset ℕ) (u : Cut) : N s u = #{d ∈ s | Hits d u} := by
  simp [N,digit]

lemma N_late {Y : ℕ} {E : Set ℕ} (he : ∀ d ∈ s, d ∈ E ∧ Y < d) (u : Cut)
    (hu : u ∉ late E Y) : N s u = 0 := by
  apply sum_eq_zero
  intro d hd
  exact ite_eq_right fun h => hu ⟨d,⟨(he _ hd).1,h⟩,(he _ hd).2⟩

lemma prune_bound {Y : ℕ} {E : Set ℕ} (he : ∀ d ∈ s, d ∈ E ∧ Y < d)
    (hs : Positive s) {A : ℝ} (ha : 0 < A) :
    mass s ≤ A * μ.real (late E Y) + (∫ u, N s u ^ 2 ∂μ)/A := by
  have hi := (integrable_digit (late_meas E Y)).const_mul A
  have hj : Integrable (fun u => N s u ^ 2) μ := ((((size_span s).cyl hs.span_pos).cont hs.span_pos).pow 2).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [← N_expect hs,← integral_digit (late_meas E Y),← integral_const_mul,← integral_div,
    ← integral_add hi (hj.div_const A)]
  apply integral_mono (N_integrable s) (hi.add (hj.div_const A))
  intro u
  change N s u ≤ A * digit (late E Y) u + N s u ^ 2 / A
  by_cases hu : u ∈ late E Y
  · rw [show digit (late E Y) u = 1 from ite_eq_left hu,mul_one,← sub_le_iff_le_add',
      le_div_iff₀ ha]
    nlinarith [sq_nonneg (N s u - A),sq_nonneg (N s u)]
  rw [N_late he u hu]
  have := (digit_bound (late E Y) u).1
  positivity

end Carries
