module
public import Patterns.Quantiles

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box Real
open scoped Classical
variable {K c : ℕ} {u : ℝ}

def active {σ : Type*} [Fintype σ] (h : σ → ℕ) (x : σ → ℤ) (a : ℕ) :=
  univ.filter fun i => 1 ≤ (a:ℤ)+1-x i ∧ (a:ℤ)+1-x i ≤ h i

lemma count {σ : Type*} [Fintype σ] (h : σ → ℕ) {x : σ → ℤ} (hx : x ∈ samples h) (a : ℕ) :
    ((active h x a).card:ℝ) =
      tally (fun _ => a) x - tally (fun i => a-h i) x := by
  unfold tally active
  rw [← sum_sub_distrib,← sum_boole]
  apply sum_congr rfl
  intro i _
  have := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  simp only [bit]
  split_ifs <;> first | norm_num; done | omega

def balanced (K c : ℕ) (u : ℝ) (x : Place K → ℤ) :=
  ∀ a ∈ Icc 2 (2*K), |((active (size c) x a).card:ℝ) - 2*c| ≤ 8*u*c+2

structure Feasible (K c : ℕ) (u : ℝ) : Prop where
  space : 2*c ≤ copies K
  pos : 0 < u
  unit : u ≤ 1
  small : 16*(places K+1:ℝ)*exp (-(2*u^2*c)) ≤ 1

theorem enough (hz : Feasible K c u) :
    ∃ T : Finset (Place K → ℤ), (samples (size (K:=K) c)).card ≤ 2*T.card ∧
      T ⊆ samples (size c) ∧ ∀ x ∈ T, balanced K c u x := by
  let h := size (K:=K) c
  let I := Icc 2 (2*K)
  have hh : ∀ i, 0 < h i := fun i => (bounds c i).1
  have ht (a) (ha : a ∈ I) : ∑ i, delta a (h i) = 2*c :=
    total hz.space a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  obtain ⟨D,hD,hD'⟩ := quantiles (c:=(c:ℝ)) hh I (fun a _ => a)
    (fun _ _ h _ => h) hz.pos hz.unit (fun a ha => (sum_le_sum
      (fun i _ => (variance a _ (hh i)).1)).trans_eq (ht a ha))
  obtain ⟨E,hE,hE'⟩ := quantiles (c:=(c:ℝ)) hh I (fun a i => a-h i)
    (fun _ _ h _ => Nat.sub_le_sub_right h _) hz.pos hz.unit (fun a ha => (sum_le_sum
      (fun i _ => (variance a _ (hh i)).2)).trans_eq (ht a ha))
  refine ⟨samples h \ (D ∪ E),?_,sdiff_subset,?_⟩
  · have hl := mul_le_mul_of_nonneg_left hz.small (Nat.cast_nonneg (α:=ℝ) (samples h).card)
    rw [count_places] at hD hE
    have hc : 2*(D.card+E.card) ≤ (samples h).card := by
      exact_mod_cast (by linarith : (2:ℝ)*(D.card+E.card) ≤ (samples h).card)
    have := card_le_card_sdiff_add_card (s:=samples h) (t:=D ∪ E)
    have := card_union_le D E
    change (samples h).card ≤ _
    omega
  intro x hx a ha
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  have h1 := abs_le.mp (hD' x hx (fun h => hn (mem_union_left _ h)) a ha)
  have h2 := abs_le.mp (hE' x hx (fun h => hn (mem_union_right _ h)) a ha)
  have hp := ht a ha
  unfold delta at hp
  rw [sum_sub_distrib] at hp
  unfold diff mean at h1 h2
  change |((active h x a).card:ℝ) - 2*c| ≤ _
  rw [count h hx,abs_le]
  constructor <;> linarith

#print axioms Patterns.Prism.enough
end Prism

end Patterns
