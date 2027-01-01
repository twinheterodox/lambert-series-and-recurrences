module
public import NormalLambert.Cells

@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {a c f g : Row} {n i j k q b m : ℕ} {x : ℝ}
def exponent (q k : ℕ) : ℝ := Real.log k / Real.log q

def fiber (b q : ℕ) (x : ℝ) : Set ℝ :=
  {z | ∃ f, Digits q f ∧ value f b = x ∧ code q f = z}

def slice (b k : ℕ) (x : ℝ) (U : Set Row) : Set ℝ :=
  {z | ∃ a c, Digits b a ∧ Digits k c ∧ value (joinRow b a c) b = x ∧
    c ∈ U ∧ code (b*k) (joinRow b a c) = z}

lemma base_mul (hb : 2 ≤ b) (hk : 2 ≤ k) : 2 ≤ b*k := by nlinarith

lemma exponent_pos (hq : 2 ≤ q) (hk : 2 ≤ k) : 0 < exponent q k :=
  div_pos (Real.log_pos (one_lt hk)) (Real.log_pos (one_lt hq))

lemma scale_power (hq : 2 ≤ q) (hk : 2 ≤ k) (n : ℕ) :
    ENNReal.ofReal (scale q n) ^ exponent q k = ENNReal.ofReal (scale k n) := by
  have hp := scale_pos hq n
  have h := (Real.log_pos (one_lt hq)).ne'
  have pq : (0:ℝ) < q := by linarith [one_lt hq]
  have pk : (0:ℝ) < k := by linarith [one_lt hk]
  rw [ENNReal.ofReal_rpow_of_nonneg hp.le (exponent_pos hq hk).le,
    Real.rpow_def_of_pos hp,← Real.exp_log (scale_pos hk n)]
  congr 2
  rw [scale,scale,Real.log_div one_ne_zero (by positivity), Real.log_div one_ne_zero
    (by positivity),Real.log_pow,Real.log_pow,Real.log_one,exponent]
  field_simp
  ring

def suffixRow (m : ℕ) (a : Row) : Row := fun i => if i = 0 then 0 else a (m+i)

def extensions (k m t : ℕ) (U : Finset Row) : Finset Row :=
  (words k (m+t)).filter fun c => cut m c ∈ U

lemma ext_size (hk : 0 < k) (m t : ℕ) (U : Finset Row) :
    (extensions k m t U).card ≤ U.card * k^t := by
  rw [← size_words hk t, ← card_product]
  apply card_le_card_of_injOn (fun c => (cut m c,suffixRow m c))
  · intro c hc
    obtain ⟨h,d⟩ := mem_filter.mp hc
    obtain ⟨hd,hz⟩ := (mem_words hk).mp h
    apply mem_product.mpr
    refine ⟨d,(mem_words hk).mpr ⟨⟨by simp [suffixRow],fun i => ?_⟩, fun i hi => ?_⟩⟩
    · change (if i = 0 then 0 else c (m+i)) < k
      split
      · exact hk
      · exact hd.2 _
    · change (if i = 0 then 0 else c (m+i)) = 0
      rw [ite_eq_right (by omega : i ≠ 0),hz _ (by omega)]
  · intro c _ d _ h
    have h₁ : cut m c = cut m d := congrArg Prod.fst h
    have h₂ : suffixRow m c = suffixRow m d := congrArg Prod.snd h
    funext i
    by_cases hi : i ≤ m
    · exact cut_eq.mp h₁ i hi
    simpa only [suffixRow, ite_eq_right (by omega : i-m ≠ 0), Nat.add_sub_of_le
      (by omega : m ≤ i)] using congrFun h₂ (i-m)

def cylinders (m : ℕ) (U : Finset Row) : Set Row := {c | cut m c ∈ U}

def tops (b k : ℕ) (x : ℝ) (m t : ℕ) (U : Finset Row) : Finset Row :=
  (extensions k m t U).biUnion fun c =>
    (options b k x (m+t) c).image (fun a => joinRow b a c)

lemma top_size (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) (m t : ℕ) (U : Finset Row) :
    (tops b k x m t U).card ≤ U.card * k^t * (2*(b*k)+1) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ extensions k m t U, (2*(b*k)+1) :=
      sum_le_sum fun c _ => card_image_le.trans (few_options hb hk _ _ _)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (ext_size (by omega) _ _ _)

lemma top_cover (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) (m t : ℕ) (U : Finset Row) :
    slice b k x (cylinders m U) ⊆ ⋃ a : ↥(tops b k x m t U), cell (b*k) a (m+t) := by
  rintro _ ⟨a,c,ha,hc,hx,hu,rfl⟩
  have he : cut (m+t) c ∈ extensions k m t U :=
    mem_filter.mpr ⟨hc.mem _,by rw [cut_cut (by omega)];exact hu⟩
  have hd : joinRow b (cut (m+t) a) (cut (m+t) c) ∈ tops b k x m t U :=
    mem_biUnion.mpr ⟨_,he,mem_image.mpr ⟨_, candidate hb ha hc hx _,rfl⟩⟩
  refine Set.mem_iUnion.mpr ⟨⟨_,hd⟩,in_cell_of (base_mul hb hk) (joined ha hc)
    (joined (ha.cut _) (hc.cut _)) ?_⟩
  exact cut_eq.mpr fun i hi => by change joinRow b a c i = joinRow b (cut (m+t) a) (cut (m+t) c) i; rw [joinRow,joinRow,cut_le hi,cut_le hi]

lemma slice_bound (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) (m : ℕ) (U : Finset Row) :
    μH[exponent (b*k) k] (slice b k x (cylinders m U)) ≤
      ENNReal.ofReal ((2*((b*k:ℕ):ℝ)+1) * U.card * scale k m) := by
  have hq := base_mul hb hk
  have ht := ENNReal.tendsto_ofReal ((scale_small hq).comp (tendsto_atTop_mono
    (show ∀ t : ℕ, id t ≤ m + t from fun _ => Nat.le_add_left _ _) tendsto_id))
  rw [ENNReal.ofReal_zero] at ht
  refine (Measure.hausdorffMeasure_le_liminf_sum _ _ (fun t =>
    ENNReal.ofReal (scale (b*k) (m+t))) ht
    (fun t (a : ↥(tops b k x m t U)) => cell (b*k) a (m+t))
    (Eventually.of_forall fun _ _ => (cell_size hq _ _).le)
    (Eventually.of_forall (fun t => top_cover hb hk x m t U))).trans ?_
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  apply Eventually.of_forall
  intro t
  simp only [cell_size hq,scale_power hq hk,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (top_size hb hk x m t U))
    (scale_pos hk (m+t)).le).trans ?_
  rw [scale_add]; unfold scale
  have : (0:ℝ) < k := by linarith [one_lt hk]
  push_cast
  apply le_of_eq
  field_simp

lemma upper (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) :
    μH[exponent (b*k) k] (fiber b (b*k) x) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) ((slice_bound hb hk x 0 (words k 0)).trans_lt
    ENNReal.ofReal_lt_top)
  rintro z ⟨f,hf,hx,hz⟩
  obtain ⟨a,c,ha,hc,rfl⟩ := decompose hb hf
  exact ⟨a,c,ha,hc,hx,hc.mem 0,hz⟩

end
end NormalLambert
