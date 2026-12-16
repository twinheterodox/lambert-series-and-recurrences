module

public import PrimeWords.Scale

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


theorem test_clean (S : Finset ℕ) (R M a : ℕ) (B : ℕ → Finset ℕ) :
    test R M a (clean B S) = C id B S R M a := by
  simp only [test,clean,C,sample,id_eq,← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]

theorem test_mono {R M a : ℕ} (h : ∀ t, w t ≤ v t) :
    test R M a w ≤ test R M a v := by
  simp only [test,← sum_filter]
  exact sum_le_sum (fun t _ => h t)

theorem size_estimate {δ : ℝ} (cr : Credit B S δ E) (hd : δ ≤ 1/4)
    {X M : ℕ} (a : ℕ) (hM : 0 < M) (hx : 4*E^2 ≤ (X:ℝ)) (hm : M ≤ X^3) (hf : Free S M) :
    (X:ℝ)^4 / M * V id B S / 2 ≤ C id B S (X^4) M a ∧
    C id B S (X^4) M a ≤ 2 * ((X:ℝ)^4 / M) * V id B S := by
  obtain ⟨u,v,r,s,H,G,b,c,d⟩ := cr.bracket
  have hu : Model S u r E := by
    have h := H (T:=∅) (by simp [Apart,Free]) (Model.one ∅)
    simpa using h
  have hv : Model S v s E := by
    have h := G (T:=∅) (by simp [Apart,Free]) (Model.one ∅)
    simpa using h
  have hy := cr.valid.bounds.1.le
  have he : 4*E ≤ (X:ℝ)^4 / M * V id B S := by
    have h₁ : (X:ℝ) ≤ (X:ℝ)^4 / M := by
      rw [le_div_iff₀ (by positivity),show (X:ℝ)^4 = X*X^3 by ring]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
    calc
      _ ≤ 4*E*(V id B S*E) := le_mul_of_one_le_right (by linarith [cr.one]) cr.cover
      _ = 4*E^2*V id B S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hx.trans h₁) hy
  have hr := (abs_le.mp b).2.trans (mul_le_mul_of_nonneg_right hd hy)
  have hs := (abs_le.mp c).1
  have hw : 0 ≤ (X:ℝ)^4 / M := by positivity
  have aa := (abs_le.mp (hu (X^4) M a hM hf)).2
  have bb := (abs_le.mp (hv (X^4) M a hM hf)).1
  rw [Nat.cast_pow] at aa bb
  rw [← test_clean]
  constructor
  · refine le_trans ?_ (test_mono fun t => (d t).1)
    have sn : V id B S * (3/4) ≤ s := by linarith [mul_le_mul_of_nonneg_right hd hy]
    linarith [mul_le_mul_of_nonneg_left sn hw]
  refine le_trans (test_mono fun t => (d t).2) ?_
  linarith [mul_le_mul_of_nonneg_left hr hw,mul_nonneg hw hy]

def span (s h : ℕ) : ℕ := Z h ^ (4000*s)

theorem span_ge (s h : ℕ) (hs : 1 ≤ s) : Z h ≤ span s h :=
  Nat.le_self_pow (by omega) _

theorem span_step (s h : ℕ) (hs : 1 ≤ s) :
    4 * credit s 0 h ^ 2 ≤ (span s h : ℝ) := by
  have hz : (2:ℝ) ≤ Z h := by exact_mod_cast Z_two h
  unfold credit reserve span
  rw [Nat.cast_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_right (show 4 ≤ (Z h:ℝ)^2 by nlinarith) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

structure Plan (B : ℕ → Finset ℕ) (S : Finset ℕ) (X : ℕ) : Prop where
  val : Valid id B S
  prime : ∀ p ∈ S, p.Prime
  bound : ∀ T ⊆ S, ∀ (M a : ℕ), 0 < M → M ≤ X^3 → Free T M →
    (X:ℝ)^4 / M * V id B T / 2 ≤ C id B T (X^4) M a ∧
    C id B T (X^4) M a ≤ 2 * ((X:ℝ)^4 / M) * V id B T

theorem plan {s h : ℕ} (hs : 1 ≤ s) (H : Valid id B S) (f : Fits s 0 h B S)
    (p : ∀ i ∈ S, i.Prime) : Plan B S (span s h) := by
  refine ⟨H,p,fun T ht M a hm hu hf => ?_⟩
  exact size_estimate (budget hs (H.mono ht) (j:=0) (h:=h) (fun i hi => f i (ht hi)))
    (rem_bounds _).1 a hm (span_step s h hs) hu hf


end Screen

end PrimeWords
