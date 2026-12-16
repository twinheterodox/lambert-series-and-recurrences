module

public import PrimeWords.Bracket

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


structure Credit (B : ℕ → Finset ℕ) (S : Finset ℕ) (δ E : ℝ) : Prop where
  valid : Valid id B S
  bracket : Bracket B S δ E
  one : 1 ≤ E
  cover : 1 ≤ V id B S * E

variable {δ ε : ℝ}

theorem Credit.weaken (h : Credit B S δ E) (hd : δ ≤ ε) (he : E ≤ F) :
    Credit B S ε F := by
  have hv := h.valid.bounds.1.le
  obtain ⟨u,v,r,s,H,G,a,b,p⟩ := h.bracket
  have hh := mul_le_mul_of_nonneg_right hd hv
  exact ⟨h.valid,⟨u,v,r,s,Layer.mono H he,Layer.mono G he,a.trans hh,b.trans hh,p⟩,
    h.one.trans he,h.cover.trans (mul_le_mul_of_nonneg_left he hv)⟩

theorem Credit.empty (B : ℕ → Finset ℕ) : Credit B ∅ 0 1 := by
  refine ⟨⟨by simp,by simp,by simp,by simp⟩,
    ⟨1,1,1,1,Layer.one _,Layer.one _,by simp [V],by simp [V],by simp [clean]⟩,
    le_rfl,by simp [V]⟩

theorem Credit.join (h : Credit B S δ E) (g : Credit B T ε F) (hd : δ ≤ 1)
    (H : Valid id B (S ∪ T)) (dis : Disjoint S T) :
    Credit B (S ∪ T) (δ+6*ε) (3*E*F) := by
  have a : Apart S T := fun i hi j hj =>
    H.cop i (mem_union_left _ hi) j (mem_union_right _ hj)
      (by rintro rfl; exact disjoint_left.mp dis hi hj)
  have e := h.one
  have f := g.one
  have m := one_le_mul_of_one_le_of_one_le e f
  refine ⟨H,h.bracket.mul g.bracket a dis hd h.valid g.valid (by linarith) (by linarith),
    by linarith,?_⟩
  rw [show V id B (S ∪ T) = V id B S * V id B T from prod_union dis]
  linarith [one_le_mul_of_one_le_of_one_le h.cover g.cover]

theorem local_credit {A j : ℕ} (H : Valid id B S) (ha : ∑ i ∈ S, p id B i ≤ A) :
    Credit B S ((1/2)^(j+6)) ((2:ℝ)^(4*A) * cost B S ^ (8*A+j+6)) := by
  let k := 8*A+j+6
  have he : U id B S * (1/2)^k ≤ (1/2)^(j+6)*V id B S := by
    rw [show k=8*A+2+(j+4) by omega,pow_add,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (power_budget (k:=8*A+2) H ha le_rfl)
      (by positivity : (0:ℝ) ≤ (1/2)^(j+4))).trans ?_
    rw [show j+6=j+4+2 by omega,pow_add]
    exact le_of_eq (by ring)
  have hc := one_le_pow₀ (cost_ge B S) (n:=k)
  have hu := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=4*A)
  have hv := H.bounds.1.le
  have ht := le_mul_of_one_le_left (zero_le_one.trans hc) hu
  obtain ⟨w,r,f,hr,hw⟩ := block H k true
  obtain ⟨v,s,g,hs,hv'⟩ := block H k false
  refine ⟨H,⟨w,v,r,s,Layer.mono f ht,Layer.mono g ht,hr.trans he,hs.trans he,
    fun t => ⟨hv' t,hw t⟩⟩,one_le_mul_of_one_le_of_one_le hu hc,?_⟩
  exact H.product.trans (mul_le_mul_of_nonneg_left
    ((upper_product ha).trans (le_mul_of_one_le_right (zero_le_one.trans hu) hc)) hv)


end Screen

end PrimeWords
