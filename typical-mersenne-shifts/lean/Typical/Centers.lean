module
public import Typical.Root

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

variable (l : Label)

lemma root_limit : Tendsto (fun m => root m l) atTop (𝓝 (v l)) := by
  have a : Tendsto (fun m => 48 * u m) atTop (𝓝 0) := by
    simpa using u_tends.const_mul 48
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ a
  filter_upwards [eventually_ge_atTop 5] with m hm
  obtain ⟨h,e⟩ := root_spec hm l
  obtain ⟨c,⟨lo,hi⟩,r⟩ := speed hm l h (by norm_num : (0:ℝ) ∈ Set.Icc 0 4)
  rw [e,start_label] at r
  have z : v l = 3 * root m l * c := by
    apply mul_right_cancel₀ (up m).ne'
    linarith only [r]
  rw [Real.dist_eq,abs_le,z]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left lo h.1,
    mul_le_mul_of_nonneg_left hi h.1,mul_le_mul_of_nonneg_right h.2 (up m).le]

lemma quad_error : Tendsto (fun m => (1/3 - sec 0 0 (bits m l)) / u m) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ u_tends
  · filter_upwards with m
    have a := (sec_est (b:=0) (s:=0) (t:=0) (by norm_num) (by norm_num) (by norm_num)
      (bits m l)).2.2
    exact div_nonneg (by linarith) (up _).le
  · filter_upwards with m
    have a := (sec_est (b:=0) (s:=0) (t:=0) (by norm_num) (by norm_num) (by norm_num)
      (bits m l)).2.1
    rw [div_le_iff₀ (up m)]
    have z := bits_deficit m l
    nlinarith [z.1,z.2]

lemma curve_limit :
    Tendsto (fun m => curve (root m l * u m) (bits m l)) atTop (𝓝 (1/7)) := by
  have a : Tendsto (fun m => 1/7-u m^2) atTop (𝓝 (1/7)) := by
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] using (u_tends.pow 2).const_sub (1/7)
  have b : Tendsto (fun m => 1/7+4*u m) atTop (𝓝 (1/7)) := by
    simpa only [mul_zero,add_zero] using (u_tends.const_mul 4).const_add (1/7)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [eventually_ge_atTop 5] with m hm
    have h := scaled (root_spec hm l).1 m
    have z := bits_deficit m l
    have p := (curve_est (by linarith [tiny hm] : 4*u m ≤ 1) h (bits m l)).1
    nlinarith [z.1,z.2]
  · filter_upwards [eventually_ge_atTop 5] with m hm
    have h := scaled (root_spec hm l).1 m
    exact (curve_est (by linarith [tiny hm] : 4*u m ≤ 1) h (bits m l)).2

lemma drift_limit :
    Tendsto (fun m => (root m l - v l) / u m) atTop (𝓝 (-3/7 * v l ^ 2)) := by
  have h := (((root_limit l).mul (quad_error l)).sub
    (((root_limit l).pow 2).mul (curve_limit l))).const_mul 3
  rw [show 3 * (v l * 0 - v l ^ 2 * (1 / 7)) = -3/7 * v l ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 5] with m hm
  obtain ⟨a,e⟩ := root_spec hm l
  unfold atLabel at e
  have exp := expansion (by linarith [tiny hm] : 4*u m ≤ 1) (scaled a m) (bits m l)
  rw [e,bits_value] at exp
  have hu := up m
  apply mul_right_cancel₀ hu.ne'
  field_simp
  apply mul_right_cancel₀ hu.ne'
  linarith only [exp]

end Typical
