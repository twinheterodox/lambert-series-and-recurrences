module
public import Carries.MassBound

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical
open Sieve

def weighted (X : ℕ) (f : ℕ → ℝ) := ∑ m ∈ Icc 1 X, (m:ℝ)⁻¹ * f m

def Upward (E : Set Cut) := ∀ m : ℕ, (m:Cut) ∈ E → ∀ u, Hits m u → u ∈ E

lemma late_up (A n) : Upward (late A n) := by
  rintro m ⟨d,⟨hd,h⟩,hn⟩ u hu
  exact ⟨d,⟨hd,hu.of_dvd h.choose ((hits_nat h.choose m).mp h)⟩,hn⟩

lemma rare_up (A i) : Upward (rare A i) := by
  intro m hm u hu
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hm
  refine Set.mem_iUnion.mpr ⟨n,lt_of_lt_of_le hn (show number A n m ≤ number A n u from ?_)⟩
  apply card_le_card
  intro d hd
  obtain ⟨ha,h⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨ha,hu.of_dvd h.choose ((hits_nat h.choose m).mp h)⟩

def flag (E : Set Cut) (j m : ℕ) : ℝ :=
  if j ≤ m ∧ (↑(m+j:ℕ):Cut) ∈ E then 1 else 0

lemma flag_nn (E j m) : 0 ≤ flag E j m := by unfold flag; split <;> norm_num

lemma weighted_flag {E : Set Cut} (he : Upward E) {X : ℕ} (hx : 0 < X) (j : ℕ) :
    weighted X (flag E j) ≤ H X * (68*μ.real E) := by
  let D := scale (2*X)
  have hd : 0 < D := scale_pos _
  let s := {m ∈ Icc 1 X | j ≤ m ∧ (↑(m+j:ℕ):Cut) ∈ E}
  let g := fun m : ℕ => cell D hd (m+j)
  have hh : (↑s:Set ℕ).PairwiseDisjoint g := by
    intro m _ n _ h
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact h (Nat.add_right_cancel ((show part D hd u = m+j from hu).symm.trans hv))
  have ha : (⋃ m ∈ s, g m) ⊆ E := by
    intro u hu
    obtain ⟨m,hm,h⟩ := Set.mem_iUnion₂.mp hu
    apply he (m+j) (mem_filter.mp hm).2.2
    rw [← (show part D hd u = m+j from h)]
    exact part_hits hd u
  have hμ : ∑ m ∈ s, μ.real (g m) ≤ μ.real E := by
    rw [← measureReal_biUnion_finset hh (fun m _ => ((cell_val hd (m+j)).cyl hd).measurableSet hd)]
    exact measureReal_mono ha
  have hw : weighted X (flag E j) = ∑ m ∈ s, (m:ℝ)⁻¹ := by
    simp only [weighted,s,sum_filter,flag,mul_ite,mul_one,mul_zero]
  have hb : share D * weighted X (flag E j) ≤ 2*μ.real E := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hμ (by norm_num : (0:ℝ) ≤ 2))
    rw [hw,mul_sum,mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm',hj,_⟩ := mem_filter.mp hm
    obtain ⟨hp,hmx⟩ := mem_Icc.mp hm'
    have hp' : 0 < m := hp
    have hv : 0 < m+j := by omega
    rw [show g m = cell (scale (2*X)) (scale_pos _) (m+j) from rfl,
      cell_small (by omega) hv (by omega)]
    have hv' : (↑(m+j:ℕ):ℝ) ≤ 2*m := by exact_mod_cast (show m+j ≤ 2*m by omega)
    have ht : (m:ℝ)⁻¹ ≤ 2 * (↑(m+j:ℕ):ℝ)⁻¹ := by field_simp; linarith
    have hn : 0 ≤ share D := by unfold share; positivity
    exact (mul_le_mul_of_nonneg_left ht hn).trans_eq (mul_left_comm _ _ _)
  have hw' : 0 ≤ weighted X (flag E j) := by rw [hw]; exact sum_nonneg fun _ _ => by positivity
  have ht : 1 ≤ 34 * share D * H X := share_bound hx
  linarith [mul_le_mul_of_nonneg_right ht hw',mul_le_mul_of_nonneg_left hb (H_nn X)]

end Carries
