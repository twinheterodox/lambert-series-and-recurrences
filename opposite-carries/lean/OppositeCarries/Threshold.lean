module
public import OppositeCarries.Dimension
public import OppositeCarries.Online

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

open Real

variable {b D m : ℕ} {x : ℝ}

def padWord (w : Fin m → Fin b) (i : ℕ) :=
  if h : 3 ≤ i ∧ i < m+3 then (w ⟨i-3,by omega⟩).val else 0

lemma padWord_message (w : Fin m → Fin b) : Message b (padWord w) := by
  constructor
  · intro i hi
    simp [padWord,not_le.mpr hi]
  · intro i
    unfold padWord
    split
    · omega
    · exact Nat.zero_le _

lemma padWord_word (w : Fin m → Fin b) (i : Fin m) :
    word m (padWord w) i = (w i).val := by
  simp [word,padWord,i.isLt]

lemma Universal.full (h : Universal b D x) (hb : 2 ≤ b)
    {s : Finset (Prefix m)} (hs : MsgCover b D m x s) : b^m ≤ #s := by
  have hh : ∀ w : Fin m → Fin b, word m (padWord w) ∈ s := by
    intro w
    obtain ⟨a,ha,he,hx⟩ := h _ (padWord_message w)
    rw [← he]
    apply hs a ha
    rw [hx]
    exact ⟨le_rfl,le_add_of_nonneg_right (scale_pos hb m).le⟩
  let f : (Fin m → Fin b) → ↥s := fun w => ⟨word m (padWord w),hh w⟩
  have hinj : Function.Injective f := by
    intro w w' he
    funext i
    apply Fin.ext
    rw [← padWord_word w i,← padWord_word w' i]
    exact congrFun (congrArg Subtype.val he) i
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hinj

lemma Universal.lower (h : Universal b D x) (hb : 2 ≤ b) : b^2 ≤ D := by
  by_contra! hd
  obtain ⟨C,hC,hh⟩ := uniform_bounds hb
  obtain ⟨j,hj⟩ := exists_nat_gt (90*log C / fraction b)
  have hgt := (div_lt_iff₀ (fraction_range hb).1).mp hj
  obtain ⟨s,hs,ht⟩ := (hh D hd (j+1) (by omega)).1 x
  have he := log_bound hb hC ((Nat.cast_le (α:=ℝ) |>.mpr (h.full hb hs)).trans ht)
  rw [Nat.cast_pow,log_pow,rate_eq hb] at he
  push_cast at he
  linarith [(fraction_range hb).1]

theorem threshold (hb : 2 ≤ b) :
    (Universal b D (1/b) ↔ b^2 ≤ D) ∧ (Strategy b D 1 (1/b) ↔ b^2 ≤ D) := by
  have h := (strategy_iff (k:=1) hb (le_refl (b^2)) (by simp)).mpr (unit_common hb)
  exact ⟨⟨fun hu => hu.lower hb,fun hd => (h.more hd).universal⟩,
    ⟨fun hs => hs.universal.lower hb,fun hd => h.more hd⟩⟩

theorem binary (D : ℕ) :
    (Universal 2 D (1/2) ↔ 4 ≤ D) ∧ (Strategy 2 D 1 (1/2) ↔ 4 ≤ D) ∧
    (Strategy 2 D 0 (1/2) ↔ 5 ≤ D) :=
  ⟨(threshold (by decide)).1,(threshold (by decide)).2,(online_minima D).1⟩

theorem binary_sparse :
    0 < delta 2 ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≥ 1, ∃ s : Finset (Prefix m),
      (∀ a, Valid 3 a → value a 2 = 1/2 → word m (read 2 a) ∈ s) ∧
      (#s:ℝ) ≤ C * (2:ℝ)^((1-delta 2)*(m:ℝ)) := by
  obtain ⟨C,hC,h⟩ := uniform_bounds (b:=2) (by decide)
  refine ⟨delta_pos (by decide),C,hC,fun m hm => ?_⟩
  obtain ⟨s,hs,ht⟩ := (h 3 (by decide) m hm).1 (1/2)
  refine ⟨s,fun a ha hx => hs a ha ?_,by simpa only [growth,Nat.cast_ofNat] using ht⟩
  rw [hx]
  exact ⟨le_rfl,le_add_of_nonneg_right (scale_pos (by decide) m).le⟩

end
end OppositeCarries
