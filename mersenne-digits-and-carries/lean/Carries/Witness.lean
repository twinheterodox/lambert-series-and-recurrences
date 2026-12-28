module
public import Carries.Beyond

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

/-- A witness using only divisors and offsets bounded by n. -/
def evidence (A : Set ℕ) (d J k n : ℕ) :=
  {u : Cut | ∃ s : Finset ℕ, #s = k ∧
    ∀ j ∈ s, J < j ∧ j ≤ n ∧ 2^(d*j) < number A n (u+j)}

variable {A : Set ℕ} {d J k n : ℕ} {u v : Cut}

lemma evidence_mono (A d J k) : Monotone (evidence A d J k) := by
  rintro i j h u ⟨s,hs,he⟩
  exact ⟨s,hs,fun l hl => ⟨(he l hl).1,(he l hl).2.1.trans h,
    (he l hl).2.2.trans_le (number_mono h _)⟩⟩

lemma evidence_cyl (A d J k n) : Cyl n.factorial (· ∈ evidence A d J k n) := by
  intro u v h
  have he (j : ℕ) := number_cyl A n (h.add (j:Cut))
  simp only [evidence,Set.mem_ofPred_eq,he]

lemma evidence_all (h : ∀ J, u ∈ beyond A d J) (J k : ℕ) : u ∈ ⋃ n, evidence A d J k n := by
  rw [Set.mem_iUnion]
  induction k with
  | zero => exact ⟨0,∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨n,s,hs,he⟩ := ih
    obtain ⟨j,hj,hv⟩ := h (max J n)
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hv
    have hn : j ∉ s := fun hj' => (lt_of_le_of_lt (le_max_right _ _) hj).not_ge (he j hj').2.1
    refine ⟨max (max m j) n,insert j s,by rw [card_insert_of_notMem hn,hs],?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact ⟨by omega,by omega,lt_of_lt_of_le hm (number_mono (by omega) _)⟩
    obtain ⟨h₁,h₂,h₃⟩ := he l hl
    exact ⟨h₁,by omega,h₃.trans_le (number_mono (by omega) _)⟩

lemma evidence_limit (hk : KMY) (ha : ¬ Moderate A) (hd : 0 < d) (J k) :
    Tendsto (fun n => μ.real (evidence A d J k n)) atTop (𝓝 1) := by
  have hp := (unbounded_hits hk ha hd).mono fun u hu => evidence_all hu J k
  have he : μ (⋃ n, evidence A d J k n) = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (by filter_upwards [hp] with u h; simp [h])
  have hl := union_prob (evidence_mono A d J k)
  simpa only [Measure.real,he,ENNReal.toReal_one] using hl

lemma exponential_bound (c C : ℝ) :
    ∃ d : ℕ, 0 < d ∧ ∀ j : ℕ, 0 < j → C * (2:ℝ)^(c*j) ≤ ↑((2:ℕ)^(d*j)) := by
  obtain ⟨L,hl⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  obtain ⟨d,hd⟩ := exists_nat_gt (max 0 (c+L))
  have hp : 0 < (d:ℝ) := (le_max_left _ _).trans_lt hd
  refine ⟨d,by exact_mod_cast hp,fun j hj => ?_⟩
  push_cast
  calc
    _ ≤ (2:ℝ)^L * (2:ℝ)^(c*j) := mul_le_mul_of_nonneg_right hl.le (by positivity)
    _ = (2:ℝ)^((L:ℝ)+c*j) := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast]
    _ ≤ (2:ℝ)^((d:ℝ)*j) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hd.le) (Nat.cast_nonneg j)
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg L)]
    _ = _ := by rw [← Nat.cast_mul,Real.rpow_natCast]

end Carries
