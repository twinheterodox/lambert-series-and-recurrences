module
public import OppositeCarries.Finite

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b D : ℕ} {x : ℝ}

lemma unit_upper (hb : 2 ≤ b) : Strategy b (b^2+b-1) 0 (1/b) := by
  have hD : b^2 ≤ b^2+b-1 := by omega
  have hh := (strategy_iff (k:=1) hb (le_refl (b^2)) (by simp)).mpr (unit_common hb)
  exact (strategy_iff hb hD (by omega)).mpr (common_of_all hb (by nlinarith) (hh.more hD).universal)

lemma unit_lower (hb : 2 ≤ b) (h : Strategy b D 0 (1/b)) : cap b ≤ D := by
  by_contra! hh
  have h₁ : D ≤ b^2+b-3 := by unfold cap at hh; omega
  have hb2 : 4 ≤ b^2 := by nlinarith
  have hg : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have hD : b ≤ b^2+b-3+1 := by omega
  obtain ⟨d,_,hm,hd⟩ := (h.more h₁).live.next hb hD (by decide) (b^2-1)
  obtain ⟨hl,hu⟩ := hd.common hb hD (by decide)
  have hw := width_lt hb (by decide : 0 < 3)
  have hs := width_gt hb 3
  have he : (1:ℝ)/b = ((b:ℝ)^2-1/b)*w b 3 := by
    have := denom hb (by decide : 3 ≠ 0)
    unfold w
    field_simp
  rw [he] at hl hu
  have hw' := w_pos hb (by decide : 0 < 3)
  unfold width at hw hs
  rcases le_or_gt (b^2-1) d with hd'|hd'
  · have hd₁ : (b:ℝ)^2 ≤ (d:ℝ)+1 := by exact_mod_cast (show b^2 ≤ d+1 by omega)
    have hs' : (1-1/(b:ℝ))*w b 3 ≤ scale b 3 := by
      have := denom hb (by decide : 3 ≠ 0)
      unfold w scale
      field_simp
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hd₁ hw'.le]
  · have hi := separate hm hd'
    have hd₁ : (d:ℝ)+b+1 ≤ (b:ℝ)^2 := by exact_mod_cast (show d+b+1 ≤ b^2 by omega)
    have he' : ((b^2+b-3:ℕ):ℝ)+1-b = (b:ℝ)^2-2 := by
      rw [Nat.cast_sub (by omega : 3 ≤ b^2+b)]
      push_cast
      ring
    rw [he'] at hu
    have ha : ((b:ℝ)+1-1/b)*w b 3 ≤ ((b:ℝ)^2-2)*mass b 3 := by
      linarith [mul_le_mul_of_nonneg_right hd₁ hw'.le]
    have ht := mul_le_mul_of_nonneg_left ha (show 0 ≤ (b:ℝ)*(b-1) by nlinarith)
    have ht' := mul_lt_mul_of_pos_left hw (mul_pos hp (show 0 < (b:ℝ)^2-2 by nlinarith))
    have eq : (b:ℝ)*(b-1)*((b+1-1/b)*w b 3) = (b*(b^2-2)+1)*w b 3 := by
      field_simp
      ring
    rw [eq] at ht
    linarith

theorem unit_online (hb : 2 ≤ b) :
    (∀ D, Strategy b D 0 (1/b) → cap b ≤ D) ∧ Strategy b (b^2+b-1) 0 (1/b) :=
  ⟨fun _ h => unit_lower hb h,unit_upper hb⟩

lemma common_gap (hb : 2 ≤ b) :
    ∃ y, Common b (b^2) 2 y ∧ ¬ Strategy b (cap b) 0 y := by
  let l := ((b:ℝ)-1)*w b 3 + ((b:ℝ)^2-1)*mass b 3
  let r := (2*(b:ℝ)-1)*w b 3 + ((b:ℝ)-1)*mass b 3
  have hg : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have ht := width_lt hb (by decide : 0 < 3)
  unfold width at ht
  have hlt : l < r := by
    dsimp [l,r]
    linarith only [mul_lt_mul_of_pos_left ht hp]
  obtain ⟨y,hy,hy'⟩ := exists_between hlt
  have hw := w_pos hb (by decide : 0 < 3)
  have hm := mass_pos hb 3
  refine ⟨y,?_,?_⟩
  · unfold Common
    rw [Nat.cast_pow,mass_step hb 2]
    change ((b:ℝ)-1)*(w b 3 + mass b 3) ≤ y ∧ y ≤ ((b:ℝ)^2+1-b)*(w b 3+mass b 3)
    constructor
    · apply le_trans _ hy.le
      unfold l
      nlinarith [mul_nonneg (show 0 ≤ (b:ℝ)^2-b by nlinarith) hm.le]
    · apply le_trans hy'.le
      unfold r
      rw [mul_add ((b:ℝ)^2+1-b)]
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) hw.le)
        (mul_le_mul_of_nonneg_right (by nlinarith) hm.le)
  · intro h
    obtain ⟨d,_,hd,hv⟩ := h.live.next hb (cap_le hb) (by decide) (b-1)
    obtain ⟨hl,hu⟩ := hv.common hb (cap_le hb) (by decide)
    rw [cap_cast hb] at hu
    rcases le_or_gt d (b-1) with hh|hh
    · have h' : (d:ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
      unfold l at hy
      linarith [mul_le_mul_of_nonneg_right h' hw.le]
    · have hh' := separate hd.symm hh
      have h' : 2*(b:ℝ) ≤ d+1 := by exact_mod_cast (show 2*b ≤ d+1 by omega)
      unfold r at hy'
      linarith [mul_le_mul_of_nonneg_right h' hw.le]

theorem online_all (hb : 2 ≤ b) :
    (∀ x, Common b (b^2) 2 x → Strategy b D 0 x) ↔ b^2+b-1 ≤ D := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨y,hy,hny⟩ := common_gap hb
    exact hny ((h y hy).more (by unfold cap; omega))
  · intro hd x hx
    have hD : b^2 ≤ D := by omega
    have hh := (strategy_iff (k:=1) hb (le_refl (b^2)) (by simp)).mpr hx
    exact (strategy_iff hb hD (by omega)).mpr (common_of_all hb (by nlinarith) (hh.more hD).universal)

lemma minimum_of_miss (hb : 2 ≤ b) (hm : ¬ Strategy b (cap b) 0 (1/b)) :
    Strategy b D 0 (1/b) ↔ b^2+b-1 ≤ D := by
  refine ⟨fun h => ?_,fun h => (unit_upper hb).more h⟩
  by_contra! hd
  exact hm (h.more (by unfold cap; omega))

theorem online_minima (D : ℕ) :
    (Strategy 2 D 0 (1/2) ↔ 5 ≤ D) ∧ (Strategy 3 D 0 (1/3) ↔ 11 ≤ D) ∧
    (Strategy 4 D 0 (1/4) ↔ 19 ≤ D) :=
  ⟨minimum_of_miss (by decide) obstruction2,minimum_of_miss (by decide) obstruction3,
    minimum_of_miss (by decide) obstruction4⟩

end
end OppositeCarries
