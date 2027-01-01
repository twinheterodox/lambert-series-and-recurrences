module
public import NormalLambert.Danger
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {a c f g : Row} {n i j k q b m H t M : ℕ} {x z : ℝ}

abbrev critical (b k : ℕ) : Measure ℝ := μH[exponent (b*k) k]

lemma eventual_avoid {μ : Measure ℝ} {U : ℕ → Set ℝ} {v : ℕ → ℝ}
    (hv : Summable v) (hp : ∀ t, 0 ≤ v t) (hu : ∀ t, μ (U t) ≤ ENNReal.ofReal (v t)) :
    ∀ᵐ z ∂μ, ∀ᶠ t in atTop, z ∉ U t := by
  apply ae_eventually_notMem
  apply ne_of_lt
  refine (tsum_le_tsum hu).trans_lt ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hp hv]
  exact ENNReal.ofReal_lt_top

lemma poly_scale (hk : 2 ≤ k) (r : ℕ) :
    Summable (fun t : ℕ => (t:ℝ)^r * scale k t) := by
  have hp : (0:ℝ) < k := by linarith [one_lt hk]
  have h : ‖1/(k:ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact (div_lt_one hp).mpr (one_lt hk)
  simpa only [div_pow,one_pow,scale] using summable_pow_mul_geometric_of_norm_lt_one r h

def risky (b k H : ℕ) (x : ℝ) (r t : ℕ) : Set ℝ :=
  ⋃ i ∈ range (3*t^r), slice b k x (danger b k x i ((1+H)*t))

lemma eventually_safe (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (x : ℝ) (r : ℕ) :
    ∀ᵐ z ∂critical b k, ∀ᶠ t in atTop, z ∉ risky b k H x r t := by
  let C := (2*((b*k:ℕ):ℝ)+1)^2
  refine eventual_avoid ((poly_scale hk r).mul_left (3*C)) ?_ ?_
  · intro t
    unfold C
    have := scale_pos hk t
    positivity
  intro t
  unfold risky critical
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum (s:=range (3*t^r)) (fun i _ => danger_bound hb hk hs x i t)).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold C
  push_cast
  exact le_of_eq (by ring)

def depth (H t : ℕ) := (1+H)*t + (1+H)*t

lemma truncation (hb : 2 ≤ b) (k H r : ℕ) :
    ∀ᶠ t in atTop, ∀ i : ℕ, depth H t < i → i < 3*t^r →
      scale b (depth H t) * (((i:ℝ)+depth H t+2)*(b*k:ℕ)) ≤ scale b ((1+H)*t) := by
  have h := ((poly_scale hb r).tendsto_atTop_zero).const_mul (8 * ((b*k:ℕ):ℝ))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with t ht i hi hi'
  have hl : (i:ℝ)+depth H t+2 ≤ 8*(t:ℝ)^r := by
    exact_mod_cast (show i+depth H t+2 ≤ 8*t^r by omega)
  have hs := scale_anti hb (show t ≤ (1+H)*t by nlinarith)
  have h₁ := mul_le_mul hl hs (scale_pos hb _).le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (b*k))
  have h₃ : scale b ((1+H)*t)*(((i:ℝ)+depth H t+2)*(b*k:ℕ)) ≤ 1 := by
    linarith
  rw [show scale b (depth H t) = scale b ((1+H)*t)*scale b ((1+H)*t) from scale_add _ _ _,
    mul_assoc]
  exact mul_le_of_le_one_right (scale_pos hb _).le h₃

theorem reconstruction (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (x : ℝ) (r : ℕ) :
    ∀ᵐ z ∂critical b k, ∀ᶠ t in atTop,
      ∀ a c, Digits b a → Digits k c → value (joinRow b a c) b = x →
        code (b*k) (joinRow b a c) = z →
      ∀ m ≥ depth H t, ∀ n < 3*t^r, predict b m (depth H t) x (cut m a) c n = a n := by
  filter_upwards [eventually_safe hb hk hs x r] with z hz
  filter_upwards [hz,truncation hb k H r] with t ht h a c ha hc hx he m hm n hn
  apply correct hb hm ha hc hx (cut_cut le_rfl a)
  intro i hi hi'
  refine lt_of_le_of_lt (add_le_add le_rfl (h i (by omega) (by omega))) ?_
  by_contra! hd
  exact ht (Set.mem_biUnion (mem_range.mpr (show i < 3*t^r by omega))
    ⟨a,c,ha,hc,hx,⟨a,ha,hx,hd⟩,he⟩)

end
end NormalLambert
