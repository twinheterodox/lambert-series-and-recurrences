module
public import Carries.Resample

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def Alone (A : Set Cut) (s : ℕ) (u v : Cut) : Prop :=
  ∃ i : ℕ, s ≤ i ∧ i < 7*s ∧
    (∀ j < 8*s, u + ↑(j+1:ℕ) ∈ A ↔ j = i) ∧
    (∀ j < 8*s, v + ↑(j+1:ℕ) ∉ A)

variable {A : Set Cut} {s i L : ℕ} {u v : Cut}

lemma win_nn (L A u) : 0 ≤ win L (digit A) u := by
  rw [win_card]; positivity

lemma win_one (hi : i < L) (h : u + ↑(i+1:ℕ) ∈ A) : 1 ≤ win L (digit A) u := by
  rw [win_card]
  exact_mod_cast (Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h⟩⟩)

lemma single_site (h : win (8*s) (digit A) u = 1) (hv : win (8*s) (digit A) v = 0)
    (hl : win s (digit A) u < 1) (hr : win s (digit A) (u+↑(7*s:ℕ)) < 1) :
    Alone A s u v := by
  rw [win_card,Nat.cast_eq_one,card_eq_one] at h
  obtain ⟨i,hi⟩ := h
  have he (j : ℕ) : j < 8*s ∧ u + ↑(j+1:ℕ) ∈ A ↔ j = i := by
    have := Finset.ext_iff.mp hi j
    simpa only [mem_filter,mem_range,mem_singleton] using this
  obtain ⟨hp,ha⟩ := (he i).mpr rfl
  refine ⟨i,le_of_not_gt fun h => hl.not_ge (win_one h ha),?_,?_,?_⟩
  · by_contra! h
    have hn : u+↑(7*s:ℕ) + ↑(i-7*s+1:ℕ) ∈ A := by
      rw [add_assoc,← Nat.cast_add,show 7*s+(i-7*s+1) = i+1 by omega]
      exact ha
    exact hr.not_ge (win_one (by omega) hn)
  · intro j hj
    simpa only [hj,true_and] using he j
  intro j hj ha
  linarith [win_one hj ha]

def score (A : Set Cut) (s : ℕ) (w u : Cut) :=
  2*win (8*s) (digit A) u - win (8*s) (digit A) u ^ 2 -
    win (8*s) (digit A) u * win (8*s) (digit A) (u+w) -
    win s (digit A) u - win s (digit A) (u+↑(7*s:ℕ))

theorem score_pos {w : Cut} (h : 0 < score A s w u) :
    Alone A s u (u+w) ∧ score A s w u ≤ 1 := by
  have hl := win_nn s A u
  have hr := win_nn s A (u+↑(7*s:ℕ))
  have hn := win_nn (8*s) A u
  have hm := win_nn (8*s) A (u+w)
  have ht := mul_nonneg hn hm
  unfold score at h ⊢
  have hb : 0 < win (8*s) (digit A) u ∧ win (8*s) (digit A) u < 2 := by
    constructor <;> nlinarith
  have he : win (8*s) (digit A) u = 1 := by
    rw [win_card] at hb ⊢
    norm_cast at hb ⊢
    omega
  rw [he] at h ⊢
  have hv : win (8*s) (digit A) (u+w) = 0 := by
    have hh : win (8*s) (digit A) (u+w) < 1 := by linarith
    rw [win_card] at hh ⊢
    norm_cast at hh ⊢
    omega
  exact ⟨single_site he hv (by linarith) (by linarith),by linarith⟩

end Carries
