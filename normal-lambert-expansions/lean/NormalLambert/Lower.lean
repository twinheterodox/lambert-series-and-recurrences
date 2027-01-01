module
public import NormalLambert.Upper

@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {a c f g : Row} {n i j k q b m : ℕ} {x : ℝ}

/-- Free digits of an encoded row, allowing both expansions at endpoints. -/
def shadow (b k : ℕ) (V : Set ℝ) : Set ℝ :=
  {y | ∃ a c, Digits b a ∧ Digits k c ∧
    code (b*k) (joinRow b a c) ∈ V ∧ code k c = y}

def free (b : ℕ) (f : Row) : Row := fun i => f i / b

lemma free_cut (hb : 2 ≤ b) (ha : Digits b a) (c : Row) (n : ℕ) :
    free b (cut n (joinRow b a c)) = cut n c := by
  ext i
  unfold free
  by_cases hi : i ≤ n
  · rw [cut_le hi,cut_le hi,joinRow,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (ha.2 i),zero_add]
  · rw [cut_lt (by omega),cut_lt (by omega),Nat.zero_div]

lemma union_bound {ι : Type*} (s : Finset ι) (U : ι → Set ℝ) {V : Set ℝ}
    (h : V ⊆ ⋃ a ∈ s, U a) {r : ℝ≥0∞} (hr : ∀ a ∈ s, volume (U a) ≤ r) :
    volume V ≤ s.card * r := by
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hr

lemma shadow_cell (hb : 2 ≤ b) (hk : 2 ≤ k) {V : Set ℝ}
    (h : Metric.ediam V ≤ ENNReal.ofReal (scale (b*k) n)) :
    volume (shadow b k V) ≤ 4 * ENNReal.ofReal (scale k n) := by
  have hq := base_mul hb hk
  rcases V.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · simp [shadow]
  let U := nearby (b*k) n z
  have hU : (U.card : ℝ≥0∞) ≤ 4 := by exact_mod_cast near_size hq n z
  refine le_trans (union_bound U (fun p => cell k (free b p) n) ?_
    (fun _ _ => (cell_vol hk _ _).le)) (mul_le_mul_left hU _)
  rintro _ ⟨a,c,ha,hc,hm,rfl⟩
  have hd := (Metric.edist_le_ediam_of_mem hm hz).trans h
  rw [edist_dist] at hd
  have hm' := near hq (joined ha hc) ((ENNReal.ofReal_le_ofReal_iff (scale_pos hq n).le).mp hd)
  refine Set.mem_biUnion hm' ?_
  rw [free_cut hb ha]
  exact in_cell_of hk hc (hc.cut n) (cut_cut le_rfl c).symm

lemma shadow_size (hb : 2 ≤ b) (hk : 2 ≤ k) {V : Set ℝ} (hv : Metric.ediam V ≤ 1) :
    volume (shadow b k V) ≤ 4 * (k:ℝ≥0∞) * Metric.ediam V ^ exponent (b*k) k := by
  have hq := base_mul hb hk
  by_cases he : Metric.ediam V = 0
  · have ht := ENNReal.tendsto_ofReal (scale_small hk)
    rw [ENNReal.ofReal_zero] at ht
    have h := ENNReal.Tendsto.const_mul ht (a := 4) (by simp)
    rw [mul_zero] at h
    exact (le_of_tendsto_of_tendsto tendsto_const_nhds h
      (Eventually.of_forall fun i => shadow_cell hb hk (n:=i) (by rw [he]; exact bot_le))).trans
        (bot_le)
  have ht := ENNReal.tendsto_ofReal (scale_small hq)
  rw [ENNReal.ofReal_zero] at ht
  have hex := (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr he))).exists
  obtain ⟨n,hn⟩ : ∃ n, Nat.find hex = n+1 := by
    cases h : Nat.find hex with
    | zero =>
      have hh : ENNReal.ofReal (scale (b*k) (Nat.find hex)) < Metric.ediam V := Nat.find_spec hex
      rw [h] at hh
      simp only [scale,pow_zero,div_one,ENNReal.ofReal_one] at hh
      exact False.elim (hh.not_ge hv)
    | succ n => exact ⟨n,rfl⟩
  have h₁ : Metric.ediam V ≤ ENNReal.ofReal (scale (b*k) n) :=
    le_of_not_gt (Nat.find_min hex (show n < Nat.find hex by omega))
  have h₂ : ENNReal.ofReal (scale (b*k) (n+1)) < Metric.ediam V := hn ▸ Nat.find_spec hex
  refine (shadow_cell hb hk h₁).trans ?_
  rw [← scale_succ hk n, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ← scale_power hq hk,← mul_assoc]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow h₂.le (exponent_pos hq hk).le) _

lemma shadow_null (hb : 2 ≤ b) (hk : 2 ≤ k) {V : Set ℝ}
    (hv : μH[exponent (b*k) k] V = 0) : volume (shadow b k V) = 0 := by
  have h : volume (shadow b k V) ≤ (4*(k:ℝ≥0∞)) * μH[exponent (b*k) k] V := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le 1 (by norm_num : (0:ℝ≥0∞) < 1)
      le_rfl) _)
    rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
    refine le_iInf fun t => ?_
    rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
    refine le_iInf fun ht => ?_
    rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
    refine le_iInf fun hd => ?_
    have hsub : shadow b k V ⊆ ⋃ n, shadow b k (t n) := by
      rintro _ ⟨a,c,ha,hc,hm,rfl⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (ht hm)
      exact Set.mem_iUnion.mpr ⟨n,a,c,ha,hc,hn,rfl⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro n
    rcases (t n).eq_empty_or_nonempty with hn | hn
    · simp [hn,shadow]
    · simp only [iSup_pos hn]
      exact (shadow_size hb hk (hd n))
  simpa [hv] using h

end
end NormalLambert
