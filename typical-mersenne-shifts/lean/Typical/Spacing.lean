module
public import Typical.Mesh

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

/-- Points of a common parent are either in one small cell or
separated at the required Hölder scale throughout their two children. -/
lemma spacing {d r h s x y v w : ℝ} (hd : 0 < d) (hu : d < 1/2) (hr : 0 < r)
    (hh : 0 < h) (hb : 32*h*r^d ≤ s^d*r) (hp : |x-y| ≤ r^d)
    (he : |x-y| * r = |v-w| * (4*r^d)) :
    (grid h v = grid h w ∧ |x-y| ≤ s^d) ∨
    ∀ a b t : ℝ, |a-(t + grid h v)| ≤ 2*h → |b-(t + grid h w)| ≤ 2*h →
      |x-y| ≤ 16 * |a-b|^d := by
  obtain ⟨hv,hv'⟩ := grid_error hh v
  obtain ⟨hw,hw'⟩ := grid_error hh w
  have hdif : |v-w| ≤ |grid h v-grid h w| + 8*h := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (grid h v-grid h w),neg_le_abs (grid h v-grid h w)]
  by_cases hg : grid h v = grid h w
  · left
    refine ⟨hg, (mul_le_mul_iff_left₀ hr).mp ?_⟩
    rw [hg,sub_self,abs_zero,zero_add] at hdif
    linarith [mul_le_mul_of_nonneg_right hdif (by positivity : 0 ≤ r^d)]
  right
  intro a b t ha ha'
  have hgap := grid_gap hh hg
  have haway : |grid h v-grid h w| ≤ |a-b| + 4*h := by
    obtain ⟨a1,a2⟩ := abs_le.mp ha
    obtain ⟨b1,b2⟩ := abs_le.mp ha'
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  have hc : |v-w| ≤ 4*|a-b| := by linarith
  rcases le_total |a-b| r with hm|hm
  · apply (mul_le_mul_iff_left₀ hr).mp
    linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ r^d),
      ratio_bound hr (abs_nonneg _) hm hd (by linarith)]
  · linarith [Real.rpow_le_rpow hr.le hm hd.le,show 0 ≤ r^d by positivity]

end Typical
