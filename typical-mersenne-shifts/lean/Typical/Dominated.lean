module
public import Typical.Separate

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory
open scoped Classical

lemma u2sum : HasSum (fun i => u i ^ 2) (4/3) := by
  apply (hasSum_nat_add_iff' 1).mp
  have h := qfull 2 (by decide)
  norm_num [q] at h
  norm_num
  convert h using 1

def major (l : Label) := 48 * q l.1 ^ 2

lemma major_sum : Summable major := by
  apply (summable_sigma_of_nonneg (f:=major) (by intro l; unfold major; positivity)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  apply (qsum.summable.mul_left 24).congr
  intro k
  simp [major,tsum_fintype,q,u,pow_succ]
  field_simp
  ring

lemma amount_sum : Summable amount := by
  apply Summable.of_nonneg_of_le _ _ major_sum
  · intro l
    unfold amount
    split
    · have h := (v_range l).1
      positivity
    · exact le_rfl
  · intro l
    unfold amount major
    split
    · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · positivity

def weight (S : Set ℕ) (j : ℕ) := if j ∈ S then u j ^ 2 else 0
def bill (S : Set ℕ) (i : Index) := weight S i.1 * amount i.2
def estimate (S : Set ℕ) (m : ℕ) (i : Index) :=
  weight S i.1 * topWidth (m+i.1) i.2
def selectedEvent (S : Set ℕ) (m : ℕ) (i : Index) :=
  if i.1 ∈ S then event (m+i.1) i.2 else ∅
def trial (S : Set ℕ) (m : ℕ) := ⋃ j ∈ S, miss (m+j)

variable (S : Set ℕ)

lemma trial_eq {m : ℕ} (hm : 5 ≤ m) :
    trial S m = ⋃ i, selectedEvent S m i := by
  have e (j : ℕ) : miss (m+j) = ⋃ l, event (m+j) l := miss_eq _ (by omega)
  ext x
  simp only [trial,e,Set.mem_iUnion,selectedEvent,Prod.exists]
  constructor
  · rintro ⟨j,hj,l,h⟩
    exact ⟨j,l,by simpa [hj]⟩
  · rintro ⟨j,l,h⟩
    split at h
    · exact ⟨j,‹_›,l,h⟩
    · contradiction

lemma trial_sub (m : ℕ) : trial S m ⊆ shifts := by
  intro t h
  obtain ⟨_,h⟩ := Set.mem_iUnion.mp h
  obtain ⟨_,h⟩ := Set.mem_iUnion.mp h
  exact h.1

lemma finite_sub {A : Set ℝ} (ha : A ⊆ shifts) : volume A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by simp [shifts,Real.volume_Ioo]) (measure_mono ha)

lemma weight_nn : 0 ≤ weight S := by
  intro j
  unfold weight
  split <;> simp [sq_nonneg]

lemma weight_sum : Summable (weight S) := u2sum.summable.indicator S

lemma bill_sum : Summable (bill S) :=
  (weight_sum S).mul_of_nonneg amount_sum (weight_nn S) (by
    intro l
    simp only [Pi.zero_apply,amount]
    split
    · have a := (v_range l).1
      positivity
    · exact le_rfl)

lemma bound_sum : Summable (fun i : Index => weight S i.1 * major i.2) :=
  (weight_sum S).mul_of_nonneg major_sum (weight_nn S) (by
    intro l; simp only [Pi.zero_apply,major]; positivity)

lemma estimate_bound {m : ℕ} (hm : 5 ≤ m) (i : Index) :
    estimate S m i ∈ Set.Icc 0 (weight S i.1 * major i.2) := by
  have a : 0 ≤ weight S i.1 := weight_nn S i.1
  have b := top_bound i.2 (show 5 ≤ m+i.1 by omega)
  exact ⟨mul_nonneg a b.1,mul_le_mul_of_nonneg_left b.2 a⟩

lemma estimate_limit :
    Tendsto (fun m => ∑' i, estimate S m i) atTop (𝓝 (∑' i, bill S i)) := by
  apply tendsto_tsum_of_dominated_convergence (bound_sum S)
  · exact fun i => ((top_limit i.2).comp (tendsto_add_atTop_nat i.1)).const_mul _
  · filter_upwards [eventually_ge_atTop 5] with m hm i
    rw [Real.norm_eq_abs,abs_of_nonneg (estimate_bound S hm i).1]
    exact (estimate_bound S hm i).2

lemma upper_sum {m : ℕ} (hm : 5 ≤ m) :
    volume.real (trial S m) / u m ^ 2 ≤ ∑' i, estimate S m i := by
  have nn (i : Index) : 0 ≤ u m ^ 2 * estimate S m i :=
    mul_nonneg (sq_nonneg _) (estimate_bound S hm i).1
  have sm : Summable (estimate S m) :=
    Summable.of_nonneg_of_le (fun i => (estimate_bound S hm i).1)
      (fun i => (estimate_bound S hm i).2) (bound_sum S)
  rw [div_le_iff₀ (pow_pos (up m) 2),mul_comm,← tsum_mul_left,trial_eq S hm]
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg nn)
  rw [ENNReal.ofReal_tsum_of_nonneg nn (sm.mul_left _)]
  apply (measure_iUnion_le _).trans
  apply tsum_le_tsum
  intro i
  unfold selectedEvent estimate weight
  dsimp only
  split
  · have a : event (m+i.1) i.2 ⊆ shifts := fun _ h => h.1
    rw [← ENNReal.ofReal_toReal (finite_sub a)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc,← mul_pow,← uadd]
    exact event_size _ (by omega)
  · simp

end Typical
