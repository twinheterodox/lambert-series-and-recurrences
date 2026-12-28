module
public import Carries.AddPhase

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

variable {s t : Finset ℕ} {Z : Cut → Phase} {E : Set ℕ} {P i : ℕ}

structure Layer (Z : Cut → Phase) (E : Set ℕ) (i : ℕ) (s t : Finset ℕ) (P : ℕ) : Prop where
  close : Accurate s i P
  large : s.sup id < P
  scale : 2^(i+1) ≤ P
  nonempty : t.Nonempty
  support : ∀ d ∈ t, P ∣ d ∧ P ≤ d
  clean : ∀ d ∈ t, d ∉ E
  target : gap (phase (s ∪ t)) Z ≤ 4*q (i+1)
  charge : ∀ X, mean X (fun m => cost (atPos t (m+1))) ≤ gap (phase s) Z + 6*q (i+1)

namespace Layer
variable (h : Layer Z E i s t P)
include h

theorem pos : 0 < P := (Nat.zero_le _).trans_lt h.large

theorem positive : Positive t := fun _ hd => h.pos.trans_le (h.support _ hd).2

theorem disj : Disjoint s t := separate h.large fun _ hd => (h.support _ hd).2

theorem step : Step s (s ∪ t) P := by
  obtain ⟨d,hd⟩ := h.nonempty
  exact ⟨h.pos,subset_union_left,⟨d,mem_union_right _ hd, fun hs => disjoint_left.mp h.disj hs hd⟩,
    fun _ he hn => (h.support _ ((mem_union.mp he).resolve_left hn)).2⟩

theorem grows : P ≤ (s ∪ t).sup id := by
  obtain ⟨d,hd⟩ := h.nonempty
  exact (h.support _ hd).2.trans (above_sup (mem_union_right _ hd))

end Layer

lemma period_small (hp : 2^(i+1) ≤ P) : (1:ℝ)/P ≤ q (i+1) := by
  rw [q_eq]; exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp)

theorem build_layer (hz : Factor Z) (he : FiniteCount E) (hs : Positive s) (i : ℕ) :
    ∃ t P, Layer Z E i s t P := by
  obtain ⟨d,r,g,hd,hg,ha⟩ := hz.periodic (q_pos (i+1))
  change gap g Z ≤ q (i+1) at ha
  obtain ⟨P,hP,hl,hp,hq,_,hc⟩ := big_period hd hs 0 i
  have hdP : d ∣ P := (dvd_mul_right d _).trans hP
  have hsP : Size s P := (size_span s).mul ((dvd_mul_left _ _).trans hP)
  have hy := hsP.orbit hp
  have hr := hg.enlarge hp hdP
  obtain ⟨K,hk,hb⟩ := hr.rot.correct hy.rot hp
  obtain ⟨t,ht⟩ := clean_block K he hp
  have hj := ht.gap_bound hp hsP (separate hl fun _ h => (ht.support _ h).2) hr hk
  have hm := (hg.1.cont hd).measurable
  have hu := phase_m (hs.union (show Positive t from fun _ h => hp.trans_le (ht.support _ h).2))
  have hn := period_small hq
  refine ⟨t,P,hc,hl,hq,ht.stays,ht.support,ht.clean,?_,?_⟩
  · refine (gap_tri hu hm hz.1).trans ?_
    rw [show (3:ℝ)/P = 3*(1/P) by ring] at hj; linarith
  intro X
  have hcost := hg.cost hy hp hdP hk (by linarith)
  have hgap := gap_tri hm hz.1 (phase_m hs)
  rw [gap_symm Z (phase s)] at hgap
  refine (ht.ordinary X).trans ?_
  calc
    _ ≤ (P * gap g (phase s) + 2 + 3) / (P:ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = gap g (phase s) + 5*(1/(P:ℝ)) := by field_simp; ring
    _ ≤ _ := by linarith

end Carries
