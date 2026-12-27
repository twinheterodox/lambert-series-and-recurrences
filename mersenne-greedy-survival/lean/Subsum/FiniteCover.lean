module
public import Subsum.Zone

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

theorem union_cost {α β : Type*} {S : Finset α} {T : Finset β} {r : ℝ}
    (P : β → α → Prop) (hc : ∀ a ∈ S, ∃ j ∈ T, P j a)
    (hb : ∀ j ∈ T, (#(S.filter (P j)):ℝ) ≤ r) : (#S:ℝ) ≤ #T*r := by
  have hs : S ⊆ T.biUnion (fun j => S.filter (P j)) := by
    intro a ha
    obtain ⟨j,hj,hh⟩ := hc a ha
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ha,hh⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hb

theorem nearby_integers {S : Finset ℤ} {c r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a ∈ S, |(a:ℝ)-c| ≤ r) : (#S:ℝ) ≤ 2*r+1 := by
  refine (mul_one (#S:ℝ)).symm.le.trans
    (packed (p:=fun a : ℤ => (a:ℝ)) zero_lt_one ?_ hr hc)
  intro a _ b _ h
  have he : 1 ≤ |a-b| := by rw [abs_eq_max_neg]; omega
  exact_mod_cast he

def Signal (m n : ℕ) (x : ℝ) := 0 ≤ x ∧ x ≤ u m ∧ ∃ P, Near x m n P

theorem Signal.lt {m n : ℕ} {x : ℝ} (hx : Signal m n x) : m < n := by
  obtain ⟨_,_,_,h⟩ := hx
  exact (h.limits _ h.last).1

def Miss (m X : ℕ) (x : ℝ) := 0 ≤ x ∧ x ≤ u m ∧ ¬ Pass x X

theorem Miss.signal {m X : ℕ} {x : ℝ} (hx : Miss m X x) :
    ∃ n ∈ Icc 1 X, Signal m n x := by
  by_contra! h
  apply hx.2.2
  refine survive hx.1 hx.2.1 fun n hn P hp =>
    h n (mem_Icc.mpr ⟨Nat.zero_lt_of_lt (hp.limits _ hp.last).1,hn⟩)
      ⟨hx.1,hx.2.1,P,hp⟩

end Subsum
