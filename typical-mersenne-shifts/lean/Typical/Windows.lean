module
public import Typical.Intervals

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory
variable (l : Label)

def amount (l : Label) : ℝ := if v l < 2 then 2 * v l * q l.1 ^ 2 else 0
def slice (m : ℕ) (l : Label) : Set ℝ := if v l < 2 then core m l else ∅

lemma low_limit : Tendsto (fun m => low m l) atTop (𝓝 (2 * v l * q l.1^2)) := by
  have h := (((root_limit l).mul_const (q l.1^2)).mul
    ((u_tends.const_mul 4).const_sub (2/3))).div
      ((u_tends.const_mul 4).const_add (1/3)) (by norm_num)
  rw [show v l * q l.1^2 * (2/3-4*0)/(1/3+4*0) = 2 * v l * q l.1^2 by ring] at h
  exact h

lemma high_limit : Tendsto (fun m => high m l) atTop (𝓝 (2 * v l * q l.1^2)) := by
  have h := ((((root_limit l).add ((u_tends.pow 2).const_mul 16)).mul_const (q l.1^2)).mul
    ((u_tends.const_mul 4).const_add (2/3))).div
      ((u_tends.const_mul 4).const_sub (1/3)) (by norm_num)
  rw [show (v l + 16*0^2) * q l.1^2 * (2/3+4*0)/(1/3-4*0) = 2 * v l * q l.1^2 by ring] at h
  exact h

lemma top_limit : Tendsto (fun m => topWidth m l) atTop (𝓝 (amount l)) := by
  unfold amount
  split
  · rename_i h
    apply (high_limit l).congr'
    filter_upwards [(root_limit l).eventually (gt_mem_nhds h)] with m hm
    exact (ite_eq_left hm).symm
  · rename_i h
    apply tendsto_const_nhds.congr'
    filter_upwards [(root_limit l).eventually
      (lt_mem_nhds (lt_of_le_of_ne (not_lt.mp h) (v_ne l).symm))] with m hm
    exact (ite_eq_right (not_lt.mpr (le_of_lt hm))).symm

lemma top_bound {m : ℕ} (hm : 5 ≤ m) :
    topWidth m l ∈ Set.Icc 0 (48 * q l.1 ^ 2) := by
  have a := tiny hm
  have b := up m
  have p := (root_spec hm l).1
  have c : 0 < 1/3-4*u m := by linarith
  unfold topWidth high
  split
  · constructor
    · have h := p.1
      positivity
    · rw [div_le_iff₀ c]
      calc
        _ ≤ 5 * q l.1 ^ 2 * 1 := by
          gcongr
          · nlinarith [p.2]
          · linarith
        _ ≤ _ := by
          linarith only [mul_nonneg (sq_nonneg (q l.1)) (by linarith : 0 ≤ 1/3-4*u m-1/8),
            sq_nonneg (q l.1)]
  · exact ⟨le_rfl,by positivity⟩

lemma event_size {m : ℕ} (hm : 5 ≤ m) :
    volume.real (event m l) ≤ u m^2 * topWidth m l := by
  have h := @upper_bound m hm l
  apply (measureReal_mono (show event m l ⊆
    Set.Icc (root m l) (root m l + u m^2 * topWidth m l) from fun _ ht => h ht) (by simp [Real.volume_Icc])).trans
  rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (top_bound l hm).1))]
  linarith

lemma end_limit :
    Tendsto (fun m => root m l + u m^2 * low m l) atTop (𝓝 (v l)) := by
  simpa using (root_limit l).add ((u_tends.pow 2).mul (low_limit l))

lemma slice_sub : ∀ᶠ m in atTop, slice m l ⊆ event m l := by
  unfold slice
  split
  · rename_i h
    filter_upwards [eventually_ge_atTop 5,(end_limit l).eventually (gt_mem_nhds h)] with m hm e
    exact fun t ht => lower_bound hm l ht (ht.2.trans e)
  · exact Eventually.of_forall (fun _ => Set.empty_subset _)

lemma slice_meas (m : ℕ) : MeasurableSet (slice m l) := by
  unfold slice core
  split
  · exact measurableSet_Ico
  · exact MeasurableSet.empty

lemma slice_fin (m : ℕ) : volume (slice m l) ≠ ⊤ := by
  unfold slice core
  split <;> simp [Real.volume_Ico]

lemma slice_limit :
    Tendsto (fun m => volume.real (slice m l) / u m^2) atTop (𝓝 (amount l)) := by
  by_cases h : v l < 2
  · simp only [slice,amount,ite_eq_left h,core]
    apply (low_limit l).congr'
    filter_upwards [eventually_ge_atTop 5] with m hm
    have p := root_pos hm l
    have a := tiny hm
    have b := up m
    have c : 0 ≤ low m l := by
      have z : 0 < 2/3 - 4*u m := by linarith
      unfold low
      positivity
    rw [Real.volume_real_Ico_of_le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) c))]
    field_simp
    ring
  · simp [slice,h,amount]

end Typical
