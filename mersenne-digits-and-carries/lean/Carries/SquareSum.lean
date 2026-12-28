module
public import Carries.EvenWindow

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {D : ℕ} {f g : Cut → ℝ} {a b : ℝ}

lemma Cyl.times (hf : Cyl D f) (hg : Cyl D g) : Cyl D (fun u => f u * g u) :=
  fun _ _ he => congrArg₂ (· * ·) (hf he) (hg he)

lemma cyl_sum {ι : Type*} (s : Finset ι) {F : ι → Cut → ℝ} (hf : ∀ i ∈ s, Cyl D (F i)) :
    Cyl D (fun u => ∑ i ∈ s, F i u) :=
  fun _ _ he => sum_congr rfl fun i hi => hf i hi he

lemma cyl_cs (hd : 0 < D) (hf : Cyl D f) (hg : Cyl D g)
    (ha : (∫ u, f u ^ 2 ∂μ) ≤ a^2) (hb : (∫ u, g u ^ 2 ∂μ) ≤ b^2)
    (h0 : 0 ≤ a) (h1 : 0 ≤ b) : (∫ u, f u * g u ∂μ) ≤ a*b := by
  rw [hf.square.integral hd,mean,div_le_iff₀ (by positivity)] at ha
  rw [hg.square.integral hd,mean,div_le_iff₀ (by positivity)] at hb
  rw [(hf.times hg).integral hd,mean,div_le_iff₀ (by positivity)]
  have hh := sum_mul_sq_le_sq_mul_sq (range D) (fun i : ℕ => f i) (fun i => g i)
  have ht := hh.trans (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  exact ht.trans_eq (by ring)

lemma sum_sq_bound {ι : Type*} {F : ι → Cut → ℝ} {r : ι → ℝ}
    (hd : 0 < D) (s : Finset ι) (hf : ∀ i ∈ s, Cyl D (F i)) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hs : ∀ i ∈ s, (∫ u, F i u ^ 2 ∂μ) ≤ (r i)^2) :
    (∫ u, (∑ i ∈ s, F i u)^2 ∂μ) ≤ (∑ i ∈ s, r i)^2 := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  have hi (i) (h : i ∈ s) (j) (k : j ∈ s) :
      Integrable (fun u => F i u * F j u) μ := cyl_int ((hf i h).times (hf j k)) hd
  rw [integral_finsetSum s fun i h => integrable_finsetSum s (hi i h)]
  refine sum_le_sum fun i h => ?_
  rw [integral_finsetSum s (hi i h)]
  exact sum_le_sum fun j k => cyl_cs hd (hf i h) (hf j k) (hs i h) (hs j k) (hr i h) (hr j k)

lemma sqrt_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∑ i ∈ s, Real.sqrt (r i) ≤ Real.sqrt (#s * ∑ i ∈ s, r i) := by
  have hh := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => Real.sqrt (r i))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [sum_congr (s₁ := s) (s₂ := s) (f := fun i => Real.sqrt (r i)^2) (g := r) rfl
    (fun i hi => Real.sq_sqrt (hr i hi))] at hh
  exact Real.le_sqrt_of_sq_le hh

lemma moment_sq {C t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t) :
    moment C t ≤ (Real.sqrt t + (C+1)*t)^2 := by
  unfold moment
  rw [add_sq,Real.sq_sqrt ht]
  linarith [show 0 ≤ (C+2)*t*Real.sqrt t by positivity,
    show 0 ≤ (C+2)*C*t^2 by positivity]

end Carries
