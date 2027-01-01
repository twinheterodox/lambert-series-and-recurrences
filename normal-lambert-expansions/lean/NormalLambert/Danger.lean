module
public import NormalLambert.Costs
public import NormalLambert.Compute
@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {a c f g : Row} {n i j k q b m H t M : ℕ} {x z : ℝ}

lemma deficit (hb : 2 ≤ b) (ha : Digits b a) (n : ℕ) :
    width b b n - (value a b - pref b a n) ≤ 2*scale b n*(1-NormalLambert.remainder b a n) := by
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/(b:ℝ))
    ((div_lt_one hp).mpr (one_lt hb))).mul_left (((b:ℝ)-1)/b)
  have e : ((b:ℝ)-1)/b * (1-1/(b:ℝ))⁻¹ = 1 := by
    have : (0:ℝ) < b-1 := by linarith [one_lt hb]
    field_simp
  rw [e] at hg
  have hr := (rem_bounds hb ha n).1.hasSum
  apply hasSum_le _ (((mass_sum hb n).mul_left ((b:ℝ)-1)).sub (after hb ha.2 n))
    ((hg.sub hr).mul_left (2*scale b n))
  intro i
  simp only [div_pow,one_pow, show n+1+i=n+(i+1) by omega]
  have hh : 0 ≤ (b:ℝ)-1-a (n+(i+1)) := by
    have : (a (n+(i+1)):ℝ)+1 ≤ b := by exact_mod_cast ha.2 _
    linarith
  have he := mul_le_mul_of_nonneg_left (w_est hb (show 0 < n+(i+1) by omega)).1 hh
  rw [scale_add] at he
  rw [← sub_mul]
  refine he.trans (le_of_eq ?_)
  unfold scale
  rw [pow_succ]
  field_simp

def danger (b _k : ℕ) (x : ℝ) (n d : ℕ) : Set Row :=
  {c | ∃ a, Digits b a ∧ value (joinRow b a c) b = x ∧
    1 ≤ NormalLambert.remainder b a n + scale b d}

lemma danger_count (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (x : ℝ) (n t : ℕ) :
    (view k (n+(1+H)*t) (danger b k x n ((1+H)*t))).card ≤
      k^n * ((2*(b*k)+1) * k^(H*t)) := by
  let E (p : Row) := (options b k x n p).image (fun a => pref b a n + width b b n)
  rw [← size_words (show 0 < k by omega) n]
  refine estimates hb hk hs _ _ E (x:=x) (fun _ _ =>
    card_image_le.trans (few_options hb hk _ _ _)) ?_
  rintro c ⟨a,ha,hx,he⟩ hc
  refine ⟨hc.mem _,_,mem_image.mpr ⟨_,candidate hb ha hc hx n,rfl⟩,?_⟩
  rw [pref_cut,← hx,value_join hb ha hc,scale_add,abs_le]
  have h := pref_error hb ha.2 n
  have h₁ := mul_le_mul_of_nonneg_left he (scale_pos hb n).le
  have h₂ := mul_pos (scale_pos hb n) (scale_pos hb ((1+H)*t))
  constructor <;> linarith [deficit hb ha n]

lemma slice_view (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) (U : Set Row) (n : ℕ) :
    μH[exponent (b*k) k] (slice b k x U) ≤
      ENNReal.ofReal ((2*((b*k:ℕ):ℝ)+1) * (view k n U).card * scale k n) := by
  refine (measure_mono ?_).trans (slice_bound hb hk x n (view k n U))
  rintro _ ⟨a,c,ha,hc,hx,hu,rfl⟩
  exact ⟨a,c,ha,hc,hx,in_view hc hu n,rfl⟩

lemma danger_bound (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (x : ℝ) (n t : ℕ) :
    μH[exponent (b*k) k] (slice b k x (danger b k x n ((1+H)*t))) ≤
      ENNReal.ofReal ((2*((b*k:ℕ):ℝ)+1)^2 * scale k t) := by
  refine (slice_view hb hk x _ (n+(1+H)*t)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (danger_count hb hk hs x n t))
    (scale_pos hk (n+(1+H)*t)).le
  have e := cost_eq hk n 0 (2*(b*k)+1) H t
  rw [zero_add,show scale k 0 = 1 by simp [scale],mul_one] at e
  rw [e] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*((b*k:ℕ):ℝ)+1)).trans ?_
  push_cast
  exact le_of_eq (by ring)

end
end NormalLambert
