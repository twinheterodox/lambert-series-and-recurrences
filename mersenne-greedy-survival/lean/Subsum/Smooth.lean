module
public import Subsum.Segment

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

def W (a : ℝ) (p : ℕ) : ℝ := 1 / (p:ℝ)^a

theorem W_nn (a : ℝ) (p : ℕ) : 0 ≤ W a p := by unfold W; positivity

@[simp] theorem W_one (a : ℝ) : W a 1 = 1 := by simp [W]

theorem W_mul (a : ℝ) (p q : ℕ) : W a (p*q) = W a p * W a q := by
  simp [W, Real.mul_rpow, mul_comm]

theorem W_le {p : ℕ} {a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) : W a p ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (Real.one_le_rpow (by exact_mod_cast hp) ha) |>.trans_eq (by simp)

theorem W_anti {p q : ℕ} {a : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (h : p ≤ q) :
    W a q ≤ W a p := one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) ha)

def smoothSet (Y N : ℕ) := (Icc 1 N).filter (Smooth Y)

theorem peel {Y p : ℕ} (h : Smooth (Y+1) p) :
    Smooth Y p ∨ ∃ q, 2 ≤ Y+1 ∧ Smooth (Y+1) q ∧ p = (Y+1)*q := by
  induction h with
  | one => exact .inl .one
  | @step b p hb hb' hp ih =>
    rcases eq_or_lt_of_le hb' with rfl|hlt
    · exact .inr ⟨p,hb,hp,rfl⟩
    rcases ih with hd|⟨q,hy,hq,rfl⟩
    · exact .inl (.step hb (by omega) hd)
    · exact .inr ⟨b*q,hy,.step hb hb' hq,mul_left_comm _ _ _⟩

theorem sum_cover {A B : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∑ i ∈ A ∪ B, f i ≤ ∑ i ∈ A, f i + ∑ i ∈ B, f i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => h i)

theorem smooth_bound {a : ℝ} (ha : 0 < a) (Y : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ∑ p ∈ smoothSet Y N, W a p ≤ C := by
  induction Y with
  | zero =>
    refine ⟨1,one_pos,fun N => ?_⟩
    have hh : smoothSet 0 N ⊆ {1} := by
      intro p hp
      cases (mem_filter.mp hp).2 with
      | one => simp
      | step hb hb' => omega
    simpa using (sum_le_sum_of_subset_of_nonneg (f:=W a) hh (fun i _ _ => W_nn _ _))
  | succ Y ih =>
    obtain ⟨C,hC,hb⟩ := ih
    have hw : 0 < 1 - W a (max 2 (Y+1)) := sub_pos.mpr (by
      have h : 1 < (↑(max 2 (Y+1):ℕ):ℝ)^a := Real.one_lt_rpow
        (by exact_mod_cast (show 1 < max 2 (Y+1) by omega)) ha
      exact (div_lt_one (by positivity)).mpr h)
    refine ⟨C / (1-W a (max 2 (Y+1))),by positivity,fun N => ?_⟩
    let S := smoothSet (Y+1) N
    let b := max 2 (Y+1)
    have hc : S ⊆ smoothSet Y N ∪ S.image (b * ·) := by
      intro p hp
      obtain ⟨ht,hp⟩ := mem_filter.mp hp
      rcases peel hp with h|⟨q,hy,hq,rfl⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,?_⟩,
          hq⟩,by rw [show b = Y+1 from max_eq_right hy]⟩)
        exact (Nat.le_mul_of_pos_left _ (by omega)).trans (mem_Icc.mp ht).2
    have hh : ∑ p ∈ S, W a p ≤ C + W a b * ∑ p ∈ S, W a p := by
      refine (sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => W_nn a i)).trans
        ((sum_cover (W_nn a)).trans (add_le_add (hb N) ?_))
      rw [sum_image (fun x _ y _ he => mul_left_cancel₀ (by unfold b; omega : b ≠ 0) he),
        mul_sum]
      exact le_of_eq (sum_congr rfl fun i _ => W_mul ..)
    rw [le_div_iff₀ hw]
    change (∑ p ∈ S, W a p)*(1-W a b) ≤ C
    linarith

end Subsum
