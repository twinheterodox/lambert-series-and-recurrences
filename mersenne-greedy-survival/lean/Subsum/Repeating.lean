module
public import Subsum.Accurate

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter Topology
variable {D q X : ℕ} {B : ℝ} {f : Filter ℕ} {S T W ε : ℕ → ℝ} {c : ℝ}

theorem normalize (hw : ∀ᶠ i in f, 0 < W i)
    (he : Tendsto ε f (𝓝 0)) (hs : ∀ᶠ i in f, |S i - c*W i| ≤ ε i * W i) :
    Tendsto (fun i => S i/W i) f (𝓝 c) := by
  have bounds : ∀ᶠ i in f, c-ε i ≤ S i/W i ∧ S i/W i ≤ c+ε i := by
    filter_upwards [hw,hs] with i hi h
    rw [le_div_iff₀ hi,div_le_iff₀ hi]
    rw [abs_le] at h
    constructor <;> linarith
  have h₁ := (tendsto_const_nhds (x:=c)).sub he
  have h₂ := (tendsto_const_nhds (x:=c)).add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

theorem ratio_limit (hw : ∀ᶠ i in f, 0 < W i) (he : Tendsto ε f (𝓝 0))
    (hs : ∀ᶠ i in f, |S i - W i| ≤ ε i * W i) (ht : ∀ᶠ i in f, |T i - E*W i| ≤ ε i * W i) :
    Tendsto (fun i => S i/T i) f (𝓝 (1/E)) := by
  have h₁ := normalize (S:=S) (c:=1) hw he (by simpa using hs)
  have h₂ := normalize (S:=T) hw he ht
  refine (h₁.div h₂ E_pos.ne').congr' ?_
  filter_upwards [hw] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

theorem accurate_limit {d q X : ℕ → ℕ} (hd : Tendsto d f atTop)
    (hp : ∀ᶠ i in f, 0 < q i) (hg : ∀ᶠ i in f, Accurate (d i) (q i) (X i)) :
    Tendsto (fun i => passCount (q i) (X i)/allCount (q i)) f (𝓝 (1/E)) := by
  have he : Tendsto (fun i => 6/(d i:ℝ)) f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  exact ratio_limit (W:=fun i => ((q i).totient:ℝ))
    (hp.mono fun _ h => Nat.cast_pos.mpr (Nat.totient_pos.mpr h))
    he (hg.mono fun _ h => h.survivors) (hg.mono fun _ h => h.total)

theorem depth_ge (hB : 1 < B) (hd : 1 ≤ D) : D ≤ depth B D := by
  apply Nat.le_floor
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast hd) hB.le

def periodDen (D : ℕ) (s : Bool) := 2*modulus D s

theorem period_bounds (hd : 1 ≤ D) (s : Bool) :
    2^D ≤ periodDen D s ∧ periodDen D s ≤ 2^(2*D+2) ∧ 2 ≤ periodDen D s := by
  obtain ⟨hl,hu⟩ := modulus_bounds hd s
  have hh : 2 ≤ 2^D := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
  refine ⟨hl,?_,hh.trans hl⟩
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (by omega : D+2 ≤ 2*D+2))
  rw [pow_add,periodDen]
  omega

theorem repeating_limit (hB : 1 < B) (s : Bool) :
    Tendsto (fun D : ℕ => passCount (periodDen D s) (depth B D)/allCount (periodDen D s))
      atTop (𝓝 (1/E)) := by
  obtain ⟨k,hk⟩ := exists_nat_ge B
  refine accurate_limit (q:=fun D => periodDen D s) (X:=fun D => depth B D)
    (d:=id) tendsto_id ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with D hd
    exact lt_of_lt_of_le (by decide) (period_bounds hd s).2.2
  filter_upwards [eventually_ge_atTop 1,choices (by decide : 64 ≤ 64) (le_refl (0:ℝ))
    (by norm_num) k] with D hd hg
  obtain ⟨h₁,h₂,h₃⟩ := period_bounds hd s
  have ht := depth_le (by linarith : 0 ≤ B) hk (Nat.cast_nonneg D)
    (by linarith : (D:ℝ) ≤ (D:ℝ)+1)
  have hx := (Nat.mul_le_mul_left 2 ht).trans hg.2
  have hl := hg.1.lim₃.1
  have hv := depth_ge hB hd
  change Accurate D _ _
  exact accurate hg.1 (by omega) h₂ h₃ (by omega) (by omega) (periodic_leak hg.1 hx s)

end Subsum
