module
public import Subsum.Threshold

@[expose] public section

noncomputable section
namespace Subsum
open Finset

def large (Y : ℕ) (l : List ℕ) := (l.filter fun d => decide (Y < d)).prod

variable {Y Z m v s t N : ℕ} {a x : ℝ} {l : List ℕ}

theorem large_split (h : Y ≤ Z) (l : List ℕ) : large Y l = mid Y Z l * large Z l := by
  induction l with
  | nil => simp [large,mid]
  | cons d l ih =>
    rw [mid_step]
    have he (z : ℕ) : large z (d::l) = (if z < d then d else 1) * large z l := by
      by_cases hh : z < d <;> simp [large,hh]
    rw [he,he Z,ih]
    split_ifs <;> first | omega | ring

theorem large_one (h : Route m v s t l) : large 1 l = l.prod := by
  induction h with
  | root => simp [large]
  | @via _ _ _ _ _ d _ _ _ _ hd _ _ ih =>
    unfold large at ih ⊢
    simp [show 1 < d by omega,ih]

theorem large_pos (h : Route m v s t l) (Y : ℕ) : 0 < large Y l := by
  induction h with
  | root => simp [large]
  | @via _ _ _ _ _ d _ _ _ _ hd _ _ ih =>
    unfold large at ih ⊢
    by_cases hh : Y < d <;> simp [hh,ih,show 0 < d by omega]

def Covers (K : MatrixN) (N Y k : ℕ) (a x : ℝ) := ∀ {m v s t : ℕ} {l : List ℕ},
  Route m v s t l → m < v → 2*s ≤ m → v ≤ N →
    ∃ q : ℕ, 0 < q ∧ q^k ≤ large Y l ∧ W a l.prod * W 2 q * x^s ≤ K v t

theorem bands (ha : 0 < a) (hx : 0 ≤ x) (hx' : x < 1) (k Y : ℕ) :
    ∃ C > (0:ℝ), ∀ N, ∃ K, Control K C ∧ Covers K N Y k a x := by
  induction k generalizing Y with
  | zero =>
    obtain ⟨Z,hZ,C,hC,h⟩ := threshold ha hx hx' Y
    refine ⟨C,hC,fun N => ⟨_,h N (N+1),?_⟩⟩
    intro m v s t l hl hv hs hn
    exact ⟨mid Y Z l,hl.mid_pos ..,by rw [pow_zero]; exact large_pos hl Y,
      forest_dominates ha.le hx hx'.le (by omega) hl hv hs hn
        (Nat.lt_succ_of_le (hl.length_le.trans hn))⟩
  | succ k ih =>
    obtain ⟨Z,hZ,C,hC,h⟩ := threshold ha hx hx' Y
    obtain ⟨D,hD,g⟩ := ih Z
    refine ⟨C+D,by positivity,fun N => ?_⟩
    obtain ⟨K,hK,hk⟩ := g N
    refine ⟨_,(h N (N+1)).add hK,?_⟩
    intro m v s t l hl hv hs hn
    obtain ⟨q,hq,hu,he⟩ := hk hl hv hs hn
    have hp := hl.mid_pos Y Z
    refine ⟨min (mid Y Z l) q,lt_min hp hq,?_,?_⟩
    · rw [pow_succ',large_split hZ.le]
      exact Nat.mul_le_mul (min_le_left ..)
        ((Nat.pow_le_pow_left (min_le_right ..) k).trans hu)
    rcases le_total (mid Y Z l) q with hh|hh
    · rw [min_eq_left hh]
      exact le_add_of_le_of_nonneg (forest_dominates ha.le hx hx'.le (by omega) hl hv hs hn
        (Nat.lt_succ_of_le (hl.length_le.trans hn))) (hK.nn ..)
    · rw [min_eq_right hh]
      exact le_add_of_nonneg_of_le ((h N (N+1)).nn ..) he

end Subsum
