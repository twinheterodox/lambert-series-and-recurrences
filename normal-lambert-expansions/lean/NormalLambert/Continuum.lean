module
public import NormalLambert.Normality
public import Mathlib.Topology.MetricSpace.Perfect

@[expose] public section
namespace NormalLambert
open Finset MeasureTheory LargeBases
open scoped Classical ENNReal
noncomputable section

variable {b k : ℕ} {x : ℝ}

lemma abundance (hb : 2 ≤ b) (hk : 2 ≤ k) (hx : 0 < x) (hu : x < width b (b*k) 0) :
    ∃ F : (ℕ → Bool) → Row, Function.Injective F ∧
      ∀ i, Digits (b*k) (F i) ∧ value (F i) b = x ∧ Normal (b*k) (F i) := by
  obtain ⟨n,m,a,f,ha,hf,he,hl⟩ := interior hb hk hx hu
  let V := exceptional b (b*k) x
  let S := lost b k x m f ∪ shadow b k V
  let D := cell k f (m+n)
  have hS : volume S < volume D := by
    apply (measure_union_le _ _).trans_lt
    rw [shadow_null hb hk (normality hb hk x),add_zero,cell_vol hk]
    exact hl
  obtain ⟨O,hO,ho,hlt⟩ := S.exists_isOpen_lt_of_lt (volume D) hS
  have hunc : ¬ (D \ O).Countable := by
    intro h
    have hsub : D ⊆ (D \ O) ∪ O := fun y hy =>
      by by_cases he : y ∈ O;exact .inr he;exact .inl ⟨hy,he⟩
    have hμ := (measure_mono (μ:=volume) hsub).trans (measure_union_le _ _)
    rw [h.measure_zero _,zero_add] at hμ
    exact hlt.not_ge hμ
  have hcl : IsClosed (D \ O) := IsClosed.sdiff isClosed_Icc ho
  obtain ⟨g,hg,_,hi⟩ := hcl.exists_nat_bool_injection_of_not_countable hunc
  have choose_row (i : ℕ → Bool) : ∃ u, Digits (b*k) u ∧ value u b = x ∧ Normal (b*k) u ∧
      code k (free b u) = g i := by
    obtain ⟨hy,hno⟩ := hg (Set.mem_range_self i)
    obtain ⟨c,hc,heq,hcode⟩ := cell_full hk hf hy
    have hex : ∃ d, Digits b d ∧ value (joinRow b d c) b = x := by
      by_contra h
      obtain ⟨j,hj,p,hp,l,hl',ht⟩ := failure hb hk ha hc (he c hc heq) h
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
      have hc' : cut m c = cut m f := cut_eq.mpr (fun i h => cut_eq.mp heq i (by omega))
      apply hno
      apply hO
      left
      exact Set.mem_iUnion.mpr ⟨u,c,⟨hc',_,mem_image.mpr ⟨(p,l),mem_product.mpr
        ⟨hp,mem_range.mpr hl'⟩,rfl⟩,ht⟩,hc,hcode⟩
    obtain ⟨d,hd,hd'⟩ := hex
    refine ⟨_,joined hd hc,hd',?_,?_⟩
    · by_contra hn
      exact hno (hO (.inr ⟨d,c,hd,hc,⟨_,joined hd hc,hd',rfl,hn⟩,hcode⟩))
    have hf' : free b (joinRow b d c) = c := by
      funext j
      rw [free,joinRow,Nat.add_mul_div_left _ _ (by omega : 0 < b),
        Nat.div_eq_of_lt (hd.2 _),zero_add]
    rw [hf',hcode]
  choose F hF using choose_row
  refine ⟨F,?_,fun i => ⟨(hF i).1,(hF i).2.1,(hF i).2.2.1⟩⟩
  intro i j hij
  apply hi
  rw [← (hF i).2.2.2,← (hF j).2.2.2,hij]

/-- Distinct infinite bit streams give distinct records of exactly the indicated total. -/
theorem half :
    ∃ F : (ℕ → Bool) → Row, Function.Injective F ∧
      ∀ i, Digits 4 (F i) ∧ value (F i) 2 = 1/2 ∧ Normal 4 (F i) := by
  refine abundance (b:=2) (k:=2) (by decide) (by decide) (by norm_num) ?_
  have h := width_gt (b:=2) (by decide) 0
  norm_num [scale,width] at h ⊢
  linarith

end
end NormalLambert
