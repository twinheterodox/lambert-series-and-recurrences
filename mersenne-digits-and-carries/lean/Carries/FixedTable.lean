module
public import Carries.Definitions
public import Carries.SelectTable

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {M b : ℕ} {T f g : Cut → ℤ}

lemma cyl_eq (hm : 0 < M) (hf : Cyl M f) (hg : Cyl M g) (h : mistake f g < 1/M) :
    f = g := by
  have hh : Cyl M (fun u => u ∈ disagree f g) := by
    intro u v he
    simp only [disagree,Set.mem_ofPred_eq,hf he,hg he]
  have hp := (mistake_int (hf.cont hm).measurable (hg.cont hm).measurable).2
  rw [← hp,hh.digit.integral hm,mean,div_lt_div_iff_of_pos_right (by positivity)] at h
  funext u
  by_contra hu
  have ha : rep M hm u < M := by
    have : NeZero M := ⟨hm.ne'⟩
    exact ZMod.val_lt _
  have hb : (rep M hm u:Cut) ∈ disagree f g :=
    (Iff.of_eq (hh (same_rep hm u))).mp hu
  have hc := single_le_sum (f := fun i : ℕ => digit (disagree f g) i)
    (fun _ _ => (digit_bound _ _).1) (mem_range.mpr ha)
  exact h.not_ge (le_trans (le_of_eq (show digit (disagree f g) (rep M hm u) = 1
    from ite_eq_left hb).symm) hc)

lemma fixed_table (hm : 0 < M) (ht : Valued T) (hf : ∀ w : Cut, moved T (M*w) = 0) :
    ∃ g, Val M g ∧ T =ᵐ[μ] g := by
  have ha (ε : ℝ) (he : 0 < ε) : ∃ g, Val M g ∧ mistake g T < ε := by
    obtain ⟨D,hd,t,hv,h⟩ := ht (ε/3) (by positivity)
    obtain ⟨g,hg,hh⟩ := select_table hm hd hv hf
    exact ⟨g,hg,by linarith⟩
  obtain ⟨g,hg,h⟩ := ha ((1/(M:ℝ))/2) (by positivity)
  refine ⟨g,hg,?_⟩
  have hz : mistake g T = 0 := by
    by_contra hn
    have hp : 0 < mistake g T := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨f,hf,h1⟩ := ha _ hp
    have h2 := mistake_tri f T g
    rw [mistake_symm T g] at h2
    have := cyl_eq hm (hf.cyl hm) (hg.cyl hm) (by linarith)
    exact h1.ne (congrArg (fun z => mistake z T) this)
  exact EventuallyEq.symm (ae_iff.mpr ((measureReal_eq_zero_iff).mp hz))

theorem HasCarry.finite_table (h : HasCarry b T) (hb : 2 ≤ b)
    (hT : Measurable T) (ht : Valued T) (hk : KMY) : FiniteTable T := by
  obtain ⟨K,hs⟩ := h.stable hb hT hk
  have hm := Nat.factorial_pos K
  obtain ⟨g,hg,he⟩ := fixed_table hm ht (hs.fixed ht)
  obtain ⟨c,rfl⟩ := hg.expand hm
  exact ⟨K.factorial,hm,c,he⟩

end Carries
