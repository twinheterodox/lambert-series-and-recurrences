module
public import Carries.SquareSum

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def mixBound (C t : ℝ) := (Real.sqrt (t/2)+(C+1)*t)^2

variable {D R L : ℕ} {C t : ℝ}

lemma layer_norm (hc : 0 ≤ C) (ht : 0 ≤ t) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (he : ∑ i ∈ range R, r i = 2*R*t) :
    (∑ i ∈ range R, (Real.sqrt (r i)+(C+1)*r i))^2 ≤ (2*R)^2 * mixBound C t := by
  have ha := sqrt_sum (range R) r (fun i _ => hr i)
  rw [card_range,he,show (R:ℝ)*(2*R*t) = (2*R)^2*(t/2) by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)] at ha
  rw [sum_add_distrib,← mul_sum,he,mixBound,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma win_level (L R : ℕ) (a : Cut → ℕ) (ha : ∀ u, 2*a u ≤ R)
    (g : Cut → ℝ) (hg : ∀ u, (R:ℝ)*g u = a u) (u : Cut) :
    ∑ i ∈ range R, win L (digit {v | i < 2*a v}) u = 2*R*win L g u := by
  have he (v : Cut) : ∑ i ∈ range R, digit {z | i < 2*a z} v = 2*R*g v := by
    have h : (range R).filter (fun i => i < 2*a v) = range (2*a v) := by
      apply Finset.ext; intro i
      rw [mem_filter,mem_range,mem_range]
      exact and_iff_right_of_imp fun h => h.trans_le (ha v)
    trans ∑ i ∈ range R, (if i < 2*a v then (1:ℝ) else 0)
    · refine sum_congr rfl fun i _ => ?_
      by_cases hi : i < 2*a v <;> simp [digit,hi]
    rw [sum_boole,h,card_range,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,hg]
  unfold win
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ _ => he _

theorem VisitBound.levels {a : Cut → ℕ} {g : Cut → ℝ}
    (hc : VisitBound C) (hc' : 0 < C) (hd : 0 < D) (hr : 0 < R) (hl : Even L)
    (hv : Val D a) (ha : ∀ u, 2*a u ≤ R) (hg : ∀ u, (R:ℝ)*g u = a u)
    (ht : 0 ≤ t) (he : (∫ u, win L g u ∂μ) = t) :
    (∫ u, win L g u ^ 2 ∂μ) ≤ mixBound C t := by
  let A := fun i => {v | i < 2*a v}
  let F := fun i => win L (digit (A i))
  let r := fun i => ∫ u, F i u ∂μ
  have hv' (i) : Val D (fun u => u ∈ A i) := by
    intro u v h
    simp only [A,Set.mem_ofPred_eq,hv h]
  have hf (i) : Cyl D (F i) := ((hv' i).digit.cyl hd).win L
  have hp (i) : 0 ≤ r i := by
    apply integral_nonneg
    intro u
    unfold F
    rw [win_card]
    positivity
  have hn (u) : ∑ i ∈ range R, F i u = 2*R*win L g u := win_level L R a ha g hg u
  have hm : ∑ i ∈ range R, r i = 2*R*t := by
    unfold r
    rw [← integral_finsetSum _ fun i _ => cyl_int (hf i) hd]
    simp_rw [hn,integral_const_mul,he]
  have hh := sum_sq_bound (F := F) (r := fun i => Real.sqrt (r i)+(C+1)*r i)
    hd (range R) (fun i _ => hf i) (fun i _ => by have := hp i; positivity)
    (fun i _ => (hc.win_sq hd (hv' i) hl).trans (moment_sq hc'.le (hp i)))
  have hb := hh.trans (layer_norm hc'.le ht r hp hm)
  simp_rw [hn,mul_pow,integral_const_mul] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end Carries
