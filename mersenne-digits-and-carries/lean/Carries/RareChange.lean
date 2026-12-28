module
public import Carries.ChooseWindow
public import Carries.Force

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {b q J s D K : ℕ} {H T t g : Cut → ℤ}

def Stable (T : Cut → ℤ) (K : ℕ) : Prop := ∀ {D J : ℕ} {t g : Cut → ℤ}, 0 < D → J ∣ D →
  Val D t → Val J g → (∀ u ∈ disagree t g, u+(J:Cut) ∉ disagree t g) →
  μ.real (disagree t g) ≤ 1/((K:ℝ)+1) →
  μ.real (disagree t g) ≤ 64 * μ.real (disagree t T)

lemma Val.disagree (ht : Val D t) (hg : Val D g) :
    Val D (fun u => u ∈ Carries.disagree t g) := by
  intro u v he
  simp only [Carries.disagree,Set.mem_ofPred_eq,ht he,hg he]

theorem HasCarry.stable (h : HasCarry b T) (hb : 2 ≤ b) (hT : Measurable T)
    (hk : KMY) : ∃ K, Stable T K := by
  obtain ⟨q,hq,H,hh,h⟩ := h
  obtain ⟨C,hc,hv⟩ := hk.visit_bound
  obtain ⟨c,hp,hsm⟩ := small_mean C
  obtain ⟨S,hS⟩ := eventually_atTop.1 ((high_tail hh).eventually (gt_mem_nhds
    (show (0:ℝ) < c/256 by positivity)))
  obtain ⟨K,hK⟩ := small_density c hp S
  refine ⟨K,?_⟩
  intro D J t g hd hj ht hg hs hu
  let m := μ.real (disagree t g)
  let δ := μ.real (disagree t T)
  change m ≤ 64*δ
  by_contra! hδ
  have hm : 0 < m := lt_of_le_of_lt (by unfold δ; positivity) hδ
  have h0 := hK (K+1) (by omega) m (by push_cast; exact hu)
  obtain ⟨s,hs',hl,hr⟩ := choose_length hp hm h0
  obtain ⟨i,hi,ho⟩ := hv.isolate hc hsm hd hj (ht.disagree (hg.mul hj)) hs rfl hr
  have hg' := hg.cyl (Nat.pos_of_dvd_of_pos hj hd)
  have h1 := ho.trans (h.score_le hb hq hg' s i hh ((ht.cyl hd).cont hd).measurable hT hi)
  have h2 : μ.real (high H s) < c/256 := hS s hs'
  have h3 := mul_le_mul_of_nonneg_left hδ.le (show 0 ≤ 8*(s:ℝ) by positivity)
  change 8*(s:ℝ)*m/8 ≤ 2*(8*s*δ+2*μ.real (high H s)) at h1
  linarith

end Carries
