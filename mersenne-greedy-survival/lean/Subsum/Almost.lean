module
public import Subsum.Typical

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter Topology
open scoped Classical
variable {B : ℝ} {q : ℕ}

def exceptions (B : ℝ) : Set ℕ :=
  {q | ¬Accurate (level 2 q) q (steps B q)}

theorem sparse_exceptions (hB : 1 < B) :
    Tendsto (fun Q : ℕ => (#((Icc 1 Q).filter (· ∈ exceptions B)):ℝ) / Q) atTop (𝓝 0) := by
  have h : Tendsto (fun Q : ℕ => 6/(saving Q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp saving_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [typical hB,eventually_ge_atTop 1] with Q hg hQ
  obtain ⟨U,hu,hg⟩ := hg
  have hs : (Icc 1 Q).filter (· ∈ exceptions B) ⊆ U := by
    intro q hq
    obtain ⟨hh,he⟩ := mem_filter.mp hq
    by_contra hn
    obtain ⟨hp,ha,_⟩ := hg q hh hn
    have hd : level 2 q ≤ level 2 Q := Nat.div_le_div_right (Nat.log_mono_right (mem_Icc.mp hh).2)
    have hc : 6/(level 2 Q:ℝ) * q.totient ≤ 6/(level 2 q:ℝ) * q.totient := by gcongr
    exact he ⟨ha.total.trans hc,ha.survivors.trans hc⟩
  have hv : 0 < saving Q := by unfold saving; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hs)).trans hu

theorem exact_limit :
    Tendsto (fun q : ℕ => passCount q (steps B q)/allCount q)
      (atTop ⊓ 𝓟 (exceptions B)ᶜ) (𝓝 (1/E)) := by
  refine accurate_limit (q:=id) (X:=steps B) (d:=level 2)
    ((level_top (by decide)).mono_left inf_le_left)
    ((eventually_ge_atTop 1).filter_mono inf_le_left) ?_
  apply eventually_inf_principal.mpr
  exact Eventually.of_forall fun q hq => not_not.mp hq

theorem almost_every (hB : 1 < B) :
    ∃ Z : Set ℕ,
      Tendsto (fun Q : ℕ => (#((Icc 1 Q).filter (· ∈ Z)):ℝ) / Q) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ => passCount q (steps B q)/allCount q)
        (atTop ⊓ 𝓟 Zᶜ) (𝓝 (1/E)) :=
  ⟨exceptions B,sparse_exceptions hB,exact_limit⟩

end Subsum
