module
public import Typical.Basic

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

lemma small_step {r k d : ℝ} (hr : 0 < r) (hk : 0 < k) (hd : d < 1/2) :
    ∃ h : ℝ, 0 < h ∧ h ≤ r/64 ∧ 32*h*r^d ≤ (k*h^2/2)^d*r := by
  have he : 0 < 1-2*d := by linarith
  have hc := (Real.continuousAt_rpow_const 0 (1-2*d) (Or.inr he.le)).continuousWithinAt
    (s := Set.Ioi 0)
  have ht : Tendsto (fun h : ℝ => h^(1-2*d)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,Real.zero_rpow he.ne'] using hc
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ r/64 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  obtain ⟨h,hh,hu,hb⟩ := (hpos.and (hsmall.and
    (ht.eventually (ge_mem_nhds (by positivity : (0:ℝ) < (k/2)^d*r/(32*r^d)))))).exists
  change 0 < h at hh
  refine ⟨h,hh,hu,?_⟩
  change h^(1-2*d) ≤ _ at hb
  rw [Real.rpow_sub hh,Real.rpow_one,show (2:ℝ) = ↑(2:ℕ) by norm_num,
    Real.rpow_natCast_mul hh.le] at hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hb
  rw [show k*h^2/2 = k/2*h^2 by ring,Real.mul_rpow (by positivity) (by positivity)]
  linarith

lemma ratio_bound {r a d : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hal : a ≤ r)
    (hd : 0 < d) (hu : d ≤ 1) : a * r^d ≤ a^d*r := by
  rcases ha.eq_or_lt with e|h
  · simp [← e,Real.zero_rpow hd.ne']
  have hb := Real.rpow_le_rpow_of_exponent_ge (div_pos h hr) (div_le_one_of_le₀ hal hr.le) hu
  rw [Real.rpow_one,Real.div_rpow ha hr.le,div_le_div_iff₀ hr (by positivity)] at hb
  exact hb

def grid (h x : ℝ) := (⌊x / (8*h)⌋ : ℝ) * (8*h)

lemma grid_error {h : ℝ} (hh : 0 < h) (x : ℝ) : grid h x ≤ x ∧ x ≤ grid h x + 8*h := by
  have h8 : 0 < 8*h := by positivity
  exact ⟨(le_div_iff₀ h8).mp (Int.floor_le _),by
    unfold grid
    linarith [(div_lt_iff₀ h8).mp (Int.lt_floor_add_one (x/(8*h)))]⟩

lemma grid_gap {h x y : ℝ} (hh : 0 < h) (hne : grid h x ≠ grid h y) :
    8*h ≤ |grid h x-grid h y| := by
  have hb : ⌊x / (8*h)⌋ ≠ ⌊y / (8*h)⌋ := fun e => hne (by unfold grid; rw [e])
  unfold grid
  rw [← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < 8*h)]
  have he : (1:ℝ) ≤ |(⌊x / (8*h)⌋ : ℝ) - ⌊y / (8*h)⌋| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hb)
  exact le_mul_of_one_le_left (by positivity) he

end Typical
