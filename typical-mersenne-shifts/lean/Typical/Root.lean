module
public import Typical.Events

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def atLabel (m : ℕ) (l : Label) (x : ℝ) := value (x * u m) (bits m l)

variable {m : ℕ} (hm : 5 ≤ m) (l : Label)

lemma tiny (hm : 5 ≤ m) : u m ≤ 1/32 := by
  simpa [show u 5 = 1/32 by norm_num [u]] using anti hm

lemma scaled {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 4) (m : ℕ) :
    x * u m ∈ Set.Icc 0 (4 * u m) :=
  ⟨mul_nonneg hx.1 (up m).le,mul_le_mul_of_nonneg_right hx.2 (up m).le⟩

include hm in
lemma speed {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 4) (hy : y ∈ Set.Icc (0:ℝ) 4) :
    ∃ c ∈ Set.Icc (1/3-4*u m) (1/3+4*u m),
      atLabel m l x - atLabel m l y = (x-y) * u m * c := by
  have d := tiny hm
  have b : 4*u m ≤ 1 := by linarith
  have h := (sec_est b (scaled hx m) (scaled hy m) (bits m l)).2
  have a := bits_deficit m l
  refine ⟨_,⟨?_,h.2⟩,?_⟩
  · apply le_trans _ h.1
    nlinarith [a.1,a.2]
  · rw [atLabel,atLabel,sub_mul]
    exact sec_eq b (scaled hx m) (scaled hy m) _

include hm in
lemma cont_label : ContinuousOn (atLabel m l) (Set.Icc (0:ℝ) 4) := by
  suffices LipschitzOnWith 1 (atLabel m l) (Set.Icc (0:ℝ) 4) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  obtain ⟨c,⟨a,b⟩,e⟩ := speed hm l hx hy
  have d := tiny hm
  simp only [Real.dist_eq,e,abs_mul,abs_of_pos (up m),abs_of_pos (show 0 < c by linarith),
    NNReal.coe_one,one_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (up m).le)
    (show c ≤ 1 by linarith)).trans (mul_le_of_le_one_right (abs_nonneg _) (u_le m))

lemma start_label (m : ℕ) : atLabel m l 0 = 1 - u m * (v l / 3) := by
  rw [atLabel,zero_mul,bits_value]

include hm in
lemma reaches : ∃ x ∈ Set.Icc (0:ℝ) 4, atLabel m l x = 1 := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 4) (cont_label hm l)
  rw [Set.mem_Icc,start_label]
  have a := up m
  constructor
  · nlinarith [(v_range l).1]
  · have h : (4:ℝ)*u m ∈ Set.Icc 0 (4*u m) := scaled (by norm_num) _
    have h0 : (0:ℝ) ∈ Set.Icc 0 (4*u m) := ⟨le_rfl,h.1⟩
    have d := tiny hm
    have b : 4*u m ≤ 1 := by linarith
    have r := (sec_est b h h0 (bits m l)).2.1
    have z := bits_deficit m l
    have c : 1/4 ≤ sec (4*u m) 0 (bits m l) := by nlinarith [z.1,z.2]
    unfold atLabel
    linarith only [sec_eq b h h0 (bits m l),mul_le_mul_of_nonneg_left c a.le,z.2]

open scoped Classical in
def root (m : ℕ) (l : Label) : ℝ := if h : 5 ≤ m then (reaches h l).choose else 0

include hm in
lemma root_spec : root m l ∈ Set.Icc (0:ℝ) 4 ∧ atLabel m l (root m l) = 1 := by
  simpa [root,hm] using (reaches hm l).choose_spec

include hm in
lemma root_pos : 0 < root m l := by
  obtain ⟨a,b⟩ := root_spec hm l
  apply lt_of_le_of_ne a.1
  intro e
  rw [← e,start_label] at b
  nlinarith [up m,(v_range l).1]

end Typical
