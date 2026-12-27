module
public import Typical.Events

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def pole (n : ℕ) : ℂ := 2^(n+1)
def plane : Set ℂ := (Set.range pole)ᶜ
def term (A : Bits) (i : ℕ) (z : ℂ) := if A i then 1/(pole i-z) else 0
def series (A : Bits) (z : ℂ) := ∑' i, term A i z
def rest (A : Bits) (n : ℕ) (z : ℂ) := ∑' i, term A (i+n) z
def disk (n : ℕ) := Metric.ball (0:ℂ) (2^n)

lemma pole_norm (n : ℕ) : ‖pole n‖ = (2:ℝ)^(n+1) := by simp [pole]
lemma distinct : Function.Injective pole := by
  intro i j e
  have h := congrArg norm e
  rw [pole_norm,pole_norm] at h
  exact Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective h)

lemma in_plane {t : ℝ} (ht : t < 2) : (t:ℂ) ∈ plane := by
  rintro ⟨n,h⟩
  unfold pole at h
  have k : (2:ℝ)^(n+1) = t := by exact_mod_cast h
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n),pow_succ (2:ℝ) n]

lemma disk_bound {z : ℂ} {n : ℕ} (hz : z ∈ disk n) {i : ℕ} (hi : n ≤ i) :
    2^i ≤ ‖pole i - z‖ := by
  have h := norm_sub_norm_le (pole i) z
  rw [pole_norm,pow_succ] at h
  simp [disk,Metric.mem_ball] at hz
  linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi]

lemma pole_away {z : ℂ} {n : ℕ} (hz : z ∈ disk n) {i : ℕ} (hi : n ≤ i) :
    pole i - z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (disk_bound hz hi))

lemma disk_cover (z : ℂ) : ∃ n, z ∈ disk n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖z‖ (by norm_num : (1:ℝ) < 2)
  exact ⟨n,by simpa [disk,Metric.mem_ball]⟩

lemma term_bound (A : Bits) {z : ℂ} {n : ℕ} (hz : z ∈ disk n) (i : ℕ) :
    ‖term A (i+n) z‖ ≤ u i := by
  unfold term
  split
  · rw [norm_div,norm_one]
    exact (one_div_le_one_div_of_le (by positivity)
      (disk_bound hz (show n ≤ i+n by omega))).trans (anti (Nat.le_add_right i n))
  · simpa using (up i).le

lemma u_summable : Summable u := by
  apply (summable_nat_add_iff 1).mp
  exact qsum.summable

lemma series_sum (A : Bits) (z : ℂ) : Summable (fun i => term A i z) := by
  obtain ⟨n,hn⟩ := disk_cover z
  exact (summable_nat_add_iff n).mp (.of_norm_bounded u_summable (term_bound A hn))

lemma split_series (A : Bits) (n : ℕ) (z : ℂ) :
    series A z = (∑ i ∈ range n, term A i z) + rest A n z :=
  ((series_sum A z).sum_add_tsum_nat_add n).symm

lemma analytic_rest (A : Bits) (n : ℕ) : AnalyticOnNhd ℂ (rest A n) (disk n) := by
  suffices DifferentiableOn ℂ (rest A n) (disk n) from this.analyticOnNhd Metric.isOpen_ball
  apply Complex.differentiableOn_tsum_of_summable_norm (F:=fun i => term A (i+n))
    u_summable _ Metric.isOpen_ball (fun i _ h => term_bound A h i)
  intro i z hz
  unfold term
  split
  · exact (differentiableAt_const _).div (differentiableAt_const _ |>.sub
      differentiableAt_id) (pole_away hz (by omega)) |>.differentiableWithinAt
  · exact differentiableAt_const _ |>.differentiableWithinAt

lemma analytic_series (A : Bits) : AnalyticOnNhd ℂ (series A) plane := by
  intro z hz
  obtain ⟨n,hn⟩ := disk_cover z
  simp only [funext (split_series A n)]
  apply AnalyticAt.add _ (analytic_rest A n z hn)
  apply Finset.analyticAt_fun_sum
  intro i _
  have a : pole i - z ≠ 0 := sub_ne_zero.mpr fun h => hz ⟨i,h⟩
  unfold term
  split
  · exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) a
  · exact analyticAt_const

lemma series_real (A : Bits) (t : ℝ) : series A t = (value t A : ℂ) := by
  unfold series value
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  simp [term,pole,w,apply_ite Complex.ofReal]

lemma analytic_value (A : Bits) {t : ℝ} (ht : t < 2) :
    AnalyticAt ℝ (fun x => value x A) t := by
  simpa only [series_real,Complex.ofReal_re] using (analytic_series A _ (in_plane ht)).re_ofReal

end Typical
