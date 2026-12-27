module
public import Subsum.Totients
public import Subsum.Almost

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open Filter Topology
open scoped Classical
variable {Q q X : ℕ} {B : ℝ} {ev : Bool} {U : Finset ℕ}

def mass (Q : ℕ) (ev : Bool) := ∑ q ∈ family Q ev, (q.totient:ℝ)
def errorBudget (Q : ℕ) := 6/(level 2 Q:ℝ) + 4320/(saving Q:ℝ)

theorem crude (hq : q ∈ Icc 1 Q) (X : ℕ) :
    |passCount q X - q.totient| ≤ 5*(Q:ℝ) ∧
    |allCount q - E*q.totient| ≤ 5*(Q:ℝ) := by
  have hq' := mem_Icc.mp hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq'.1
  have hq₂ : (q:ℝ) ≤ Q := by exact_mod_cast hq'.2
  have hc : allCount q ≤ 2*q+1 := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    have := E_pos
    gcongr
    exact (Nat.floor_le (by positivity)).trans (by gcongr; exact E_lt_two.le)
  have hp : passCount q X ≤ allCount q := Nat.cast_le.mpr (card_filter_le _ _)
  have ht : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have he := mul_le_mul_of_nonneg_right E_lt_two.le (Nat.cast_nonneg q.totient)
  have ha : 0 ≤ passCount q X := Nat.cast_nonneg _
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [mul_nonneg E_pos.le (Nat.cast_nonneg q.totient)]

theorem mass_bound {f : ℕ → ℝ} {c : ℝ} (hq : 2 ≤ Q) (hu : saving Q * #U ≤ 6*Q)
    (hi : ∀ q ∈ Icc 1 Q, |f q - c*q.totient| ≤ 5*Q)
    (hg : ∀ q ∈ Icc 1 Q, q ∉ U → |f q - c*q.totient| ≤ 6/(level 2 Q:ℝ)*q.totient) :
    |∑ q ∈ family Q ev, f q - c * mass Q ev| ≤ errorBudget Q * mass Q ev := by
  have hs (q) (h : q ∈ family Q ev) : |f q - c*q.totient| ≤
      6/(level 2 Q:ℝ)*q.totient + (if q ∈ U then (5:ℝ)*Q else 0) := by
    have hv := (mem_filter.mp h).1
    split
    · exact (hi _ hv).trans (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]; exact hg _ hv ‹_›
  unfold mass
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hs).trans ?_)
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,errorBudget,add_mul]
  apply add_le_add le_rfl
  have ht : (#((family Q ev).filter (· ∈ U)):ℝ) * saving Q ≤ 6*Q := by
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card
      (show (family Q ev).filter (· ∈ U) ⊆ U from fun _ h => (mem_filter.mp h).2))).trans hu
  have hp : 0 < saving Q := by unfold saving; positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg Q),family_weight hq ev]

theorem aggregate_limit (hB : 1 < B) (ev : Bool) :
    Tendsto (fun Q : ℕ => (∑ q ∈ family Q ev, passCount q (steps B Q)) /
        ∑ q ∈ family Q ev, allCount q) atTop (𝓝 (1/E)) := by
  have hw : ∀ᶠ Q : ℕ in atTop, 0 < mass Q ev := by
    filter_upwards [eventually_ge_atTop 2] with Q hQ
    have hh := family_weight hQ ev
    unfold mass
    linarith [show 0 < (Q:ℝ)^2 by positivity]
  have he : Tendsto errorBudget atTop (𝓝 0) := by
    have h₁ : Tendsto (fun Q => 6/(level 2 Q:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (level_top (by decide)))
    have h₂ : Tendsto (fun Q => 4320/(saving Q:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp saving_top)
    unfold errorBudget
    simpa using h₁.add h₂
  refine ratio_limit (W:=fun Q => mass Q ev) hw he ?_ ?_
  · filter_upwards [typical hB,eventually_ge_atTop 2] with Q hg hQ
    obtain ⟨U,hu,hg⟩ := hg
    simpa only [one_mul] using mass_bound (f:=fun q => passCount q (steps B Q)) (ev:=ev)
      (c:=1) hQ hu (fun _ h => by simpa using (crude h (steps B Q)).1)
      (fun _ h hn => by simpa using (hg _ h hn).2.2.survivors)
  · filter_upwards [typical hB,eventually_ge_atTop 2] with Q hg hQ
    obtain ⟨U,hu,hg⟩ := hg
    exact mass_bound hQ hu (fun _ h => (crude h 0).2) (fun _ h hn => (hg _ h hn).2.2.total)

end Subsum
