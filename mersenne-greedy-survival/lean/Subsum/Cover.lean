module
public import Subsum.Positive

@[expose] public section

noncomputable section
namespace Subsum
open Finset

def Covered (t : ℕ) : Prop :=
  ∀ n, 32 < n → n ≤ t → ∃ y, n ≤ y ∧ y < 2*n ∧ Guard y

theorem initial : Covered 32 := fun _ h ht => (h.not_ge ht).elim

theorem cover {t y : ℕ} (ht : Covered t) (hy : Guard y) (h : y < 2*(t+1)) :
    Covered y := by
  intro n hn hny
  by_cases hu : n ≤ t
  · exact ht n hn hu
  · exact ⟨y,hny,by omega,hy⟩

theorem dyadic {t k N : ℕ} (ht : Covered t) (hN : N ≤ t) (hk : 32 ≤ k) :
    Pass (1/2^k) N := by
  refine survive (up k).le (show 1/2^k ≤ u k from le_rfl) ?_
  intro n hn A h
  have hx := (h.limits _ h.last).1
  obtain ⟨y,hy,he,hg⟩ := ht n (by omega) (hn.trans hN)
  have hh : Near (1/2^k) 32 n A :=
    ⟨h.last,fun d hd => ⟨hk.trans_lt (h.limits d hd).1,(h.limits d hd).2⟩,h.above,h.close⟩
  refine excludes hh hy he hg ⟨2^(y-k),?_⟩
  push_cast
  rw [show (2:ℝ)^y = 2^(y-k)*2^k by rw [← pow_add,Nat.sub_add_cancel (by omega : k ≤ y)]]
  field_simp

end Subsum
