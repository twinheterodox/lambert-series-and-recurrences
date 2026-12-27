module
public import Subsum.Energy

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {S : Finset ℕ} {K a i v q : ℕ}
def freq (i : ℕ) : ℕ := 2^(i-1)
def box (S : Finset ℕ) (K : ℕ) :=
  univ.image fun f : S → Fin K => ∑ j : S, (f j).val * freq j

theorem box_card (S : Finset ℕ) (K : ℕ) : #(box S K) ≤ K^#S := by
  refine card_image_le.trans ?_
  simp

theorem box_pos (S : Finset ℕ) (hK : 0 < K) : 0 < #(box S K) :=
  card_pos.mpr ((univ_nonempty_iff.mpr ⟨fun _ : S => (⟨0,hK⟩ : Fin K)⟩).image _)

theorem box_max {N : ℕ} (hs : ∀ i ∈ S, i ≤ N) (ha : a ∈ box S K) :
    a ≤ #S * (K * 2^N) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  refine (sum_le_card_nsmul _ _ _ fun i _ =>
    Nat.mul_le_mul (f i).isLt.le (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((Nat.sub_le _ _).trans (hs i i.property)))).trans ?_
  simp

theorem box_inside (hi : i ∈ S) (ha : a ∈ box S K) :
    ∃ b t : ℕ, t < K ∧ a = b + t * freq i ∧ ∀ k < K, b + k * freq i ∈ box S K := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  let j : S := ⟨i,hi⟩
  refine ⟨_,_,(f j).isLt,(sum_erase_add _ (fun u : S => (f u).val * freq u)
    (mem_univ j)).symm,fun k hk => ?_⟩
  refine mem_image.mpr ⟨Function.update f j ⟨k,hk⟩,mem_univ _,?_⟩
  rw [← sum_erase_add _ _ (mem_univ j), Function.update_self]
  congr 1
  exact sum_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.mp hu).1]

theorem edge_inside (hi : i ∈ S) (ha : a ∈ edge (box S K) (freq i)) (j : ℕ) (hj : j < K) :
    j * freq i ≤ a ∧ a - j * freq i ∈ box S K := by
  obtain ⟨ha,hn⟩ := mem_filter.mp ha
  obtain ⟨b,t,ht,rfl,h⟩ := box_inside hi ha
  have ht' : K ≤ t+1 := le_of_not_gt fun h' => hn (by
    simpa only [Nat.succ_mul,← add_assoc] using h _ h')
  have hp := Nat.mul_le_mul_right (freq i) (show j ≤ t by omega)
  have he := h (t-j) (by omega)
  rw [Nat.sub_mul] at he
  rw [Nat.add_sub_assoc hp]
  exact ⟨by omega,he⟩

set_option maxHeartbeats 800000 in
theorem edge_cost (K : ℕ) (hi : i ∈ S) :
    #(edge (box S K) (freq i)) * K ≤ #(box S K) := by
  let A := edge (box S K) (freq i) ×ˢ range K
  let f (p : ℕ × ℕ) := p.1 - p.2 * freq i
  have aux (p : ℕ × ℕ) (hp : p ∈ A) := edge_inside hi (mem_product.mp hp).1 p.2
    (mem_range.mp (mem_product.mp hp).2)
  have mono (p r : ℕ × ℕ) (hp : p ∈ A) (hr : r ∈ A) (he : f p = f r) : r.2 ≤ p.2 := by
    by_contra! hlt
    have h₁ := (aux p hp).1
    have h₂ := (aux r hr).1
    have hk := mem_range.mp (mem_product.mp hr).2
    have h := (edge_inside hi (mem_product.mp hr).1 (r.2-(p.2+1)) (by omega)).2
    rw [Nat.sub_mul,Nat.succ_mul] at h
    have hr' := Nat.mul_le_mul_right (freq i) hlt
    rw [Nat.succ_mul] at hr'
    apply (mem_filter.mp (mem_product.mp hp).1).2
    unfold f at he
    rwa [show p.1 + freq i = r.1 - (r.2 * freq i - (p.2 * freq i + freq i)) by omega]
  change #(edge (box S K) (freq i)) * K ≤ _
  rw [show #(edge (box S K) (freq i)) * K = #A by simp [A]]
  apply card_le_card_of_injOn f (fun p hp => (aux p hp).2)
  intro p hp r hr he
  have h := le_antisymm (mono _ _ hr hp he.symm) (mono _ _ hp hr he)
  have h₁ := (aux p hp).1
  have h₂ := (aux r hr).1
  unfold f at he
  rw [h] at he h₁
  exact Prod.ext (by omega) h

end Subsum
