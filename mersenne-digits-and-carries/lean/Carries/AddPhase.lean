module
public import Carries.Stationary

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

variable {s t : Finset ℕ} {P K : ℕ} {r : ℝ} {g : Cut → Phase}

lemma phase_m (hs : Positive s) : Measurable (phase s) :=
  ((((size_span s).orbit hs.span_pos).1).cont hs.span_pos).measurable

lemma N_union (hd : Disjoint s t) : N (s ∪ t) = N s + N t := by
  funext u; simp only [N,sum_union hd,Pi.add_apply]

lemma turn_add {f h : Cut → ℝ} (hf : Continuous f) (hh : Continuous h) :
    turn (f+h) = turn f + turn h := by
  funext u
  apply (turn_sum (hf.add hh) u).unique
  have he : ray (f+h) u = fun j => ray f u j + ray h u j := by
    funext j; simp only [ray,Pi.add_apply,mul_add,wrap_add]
  rw [he]
  exact (turn_sum hf u).add (turn_sum hh u)

lemma phase_union (hd : Disjoint s t) (hs : Positive s) (ht : Positive t) :
    phase (s ∪ t) = phase s + phase t := by
  rw [phase,N_union hd]
  exact turn_add (((size_span s).cyl hs.span_pos).cont hs.span_pos)
    (((size_span t).cyl ht.span_pos).cont ht.span_pos)

lemma corrected (hp : 0 < P) (hs : Size s P) (hg : Orbit P r g)
    (hc : (K:ℝ) = (2^P-1)*Int.fract (r-value s)) :
    g = phase s + turn (ideal P K) := by
  have hy := hs.orbit hp
  have hz := ideal_orbit hp K
  have he : K * weight P = Int.fract (r-value s) := by
    have ht : 0 < (2:ℝ)^P-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
    rw [weight,hc]; field_simp
  apply hg.1.on_nat (fun _ _ h => congrArg₂ (· + ·) (hy.1 h) (hz.1 h)) hp
  intro n
  rw [hg.2,hy.2,hz.2,he,wrap_pow_fract,mul_sub,wrap_sub]
  abel

lemma Cheap.gap_bound {E} (h : Cheap E P K t) (hp : 0 < P) (hs : Size s P)
    (hd : Disjoint s t) (hg : Orbit P r g)
    (hc : (K:ℝ) = (2^P-1)*Int.fract (r-value s)) :
    gap (phase (s ∪ t)) g ≤ 3 / P := by
  have ht : Positive t := fun _ he => hp.trans_le (h.support _ he).2
  rw [corrected hp hs hg hc,phase_union hd (hs.pos hp) ht]
  have he : gap (phase s + phase t) (phase s + turn (ideal P K)) =
      gap (phase t) (turn (ideal P K)) := by
    simp only [gap,Pi.add_apply,add_sub_add_left_eq_sub]
  rw [he]
  have hl := Nat.mul_pos ht.span_pos hp
  exact (turn_gap (((size_span t).mul (dvd_mul_right _ P)).cyl hl)
    ((ideal_cyl P K).mul hl (dvd_mul_left _ _)) hl).trans h.random

end Carries
