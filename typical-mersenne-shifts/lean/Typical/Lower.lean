module
public import Typical.Nested

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

lemma code_dimension {D : Set ℝ} {F : ℝ → ℝ} {d : ℝ≥0} (hd : 0 < d)
    (hi : (interior D).Nonempty)
    (hb : ∀ x ∈ D, ∀ y ∈ D, |x-y| ≤ 16 * |F x-F y|^(d:ℝ)) :
    (d:ℝ≥0∞) ≤ dimH (F '' D) := by
  let G := Function.invFunOn F D
  have hg (a : ℝ) (ha : a ∈ F '' D) : G a ∈ D ∧ F (G a) = a :=
    Function.invFunOn_pos ha
  have hs : D ⊆ G '' (F '' D) := by
    intro x hx
    have hm : F x ∈ F '' D := ⟨x,hx,rfl⟩
    obtain ⟨h,e⟩ := hg _ hm
    have H := hb (G (F x)) h x hx
    rw [e,sub_self,abs_zero,Real.zero_rpow (by positivity : (d:ℝ) ≠ 0),mul_zero] at H
    exact ⟨F x,hm,sub_eq_zero.mp (abs_nonpos_iff.mp H)⟩
  have hh : HolderOnWith 16 d G (F '' D) := by
    intro a ha b hba
    obtain ⟨h,e⟩ := hg a ha
    obtain ⟨h',e'⟩ := hg b hba
    have H := ENNReal.ofReal_le_ofReal (hb _ h _ h')
    rw [e,e',ENNReal.ofReal_mul (by norm_num)] at H
    rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) d.coe_nonneg]
    norm_num at H ⊢
    exact H
  have H := (dimH_mono hs).trans (hh.dimH_image_le hd)
  rw [Real.dimH_of_nonempty_interior hi,Module.finrank_self,Nat.cast_one,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_pos.mpr hd).ne')
    (Or.inl ENNReal.coe_ne_top),one_mul] at H
  exact H

lemma avoid_bound {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hs : I ⊆ shifts) :
    (↑(1/2:ℝ≥0):ℝ≥0∞) ≤ dimH {t ∈ I | avoids t} := by
  by_contra! h
  obtain ⟨d,hd,hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hp : 0 < d := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hd)
  have hl : (d:ℝ) < 1/2 := by exact_mod_cast (ENNReal.coe_lt_coe.mp hu)
  obtain ⟨S,hS,hg⟩ := requirements
  obtain ⟨D,F,hD,hF,hb⟩ := coding (by positivity) hl ho hi hS
  apply hd.not_ge
  apply (code_dimension hp hD hb).trans
  apply dimH_mono
  rintro t ⟨x,hx,rfl⟩
  exact ⟨(hF x hx).1,hg _ (hs (hF x hx).1) (hF x hx).2⟩

end Typical
