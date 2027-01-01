module
public import NormalLambert.Divisibility
public import NormalLambert.Reconstruction
public import NormalLambert.Moment

@[expose] public section
namespace NormalLambert
open Finset Filter
open scoped Classical
noncomputable section

structure Scale (T L Y s o : ℕ) : Prop where
  big : 10 ≤ T
  length : s ≤ L
  offset : o < s
  low : 3*L ≤ Y
  high : Y ≤ T

variable {T L Y s o n u r : ℕ}

lemma Scale.facts (h : Scale T L Y s o) :
    0 < L ∧ L ≤ T ∧ s ≤ T ∧ o < T^8 ∧ T ≤ T^6 ∧ T^6 ≤ T^7 ∧ T^7 ≤ T^8 ∧
    4*T ≤ T^6 ∧ 8*T*T ≤ T^6 := by
  obtain ⟨ht,hs,ho,hy,hT⟩ := h
  have hp (i j : ℕ) (hij : i ≤ j) := Nat.pow_le_pow_right (show 0 < T by omega) hij
  have hx : 8*T*T ≤ T^3 := by nlinarith only [Nat.mul_le_mul_right (T*T) ht]
  have hz : 4*T ≤ T^2 := by nlinarith
  have := hp 1 6 (by decide)
  rw [pow_one] at this
  have := hp 6 7 (by decide)
  have := hp 7 8 (by decide)
  have := hp 2 6 (by decide)
  have := hp 3 6 (by decide)
  omega

lemma good_scales (s H a : ℕ) (ho : o < s) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ t : ℕ in atTop,
      Scale (t^J) (depth H t) (t^2) s o ∧
      ((range ((t^J)^8) \ eligible (t^2) (t^J) a o).card:ℝ) ≤ 2*ε*(t^J:ℝ)^8 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (8 * max (2*(a:ℝ)) (max 1 (20/ε)))
  have h1 := (max_le_iff.mp (show max (2*(a:ℝ)) (max 1 (20/ε)) ≤ r/8 by linarith))
  obtain ⟨R,hR⟩ := exists_nat_gt (1/ε)
  let J := 2*33^r
  have hJ : 2 ≤ J := Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨J,by omega,?_⟩
  filter_upwards [eventually_ge_atTop (10+s+6*(1+H)+R)] with t ht
  let T := t^J
  have ht0 : 0 < t := by omega
  have hy : t^2 ≤ T := Nat.pow_le_pow_right ht0 hJ
  have ht2 : t ≤ t^2 := Nat.le_self_pow (by decide) _
  have hs : Scale T (depth H t) (t^2) s o := by
    refine ⟨by omega,?_,ho,?_,hy⟩
    · unfold depth
      nlinarith
    unfold depth
    nlinarith [Nat.mul_le_mul_right t (show 6*(1+H) ≤ t by omega)]
  refine ⟨hs,?_⟩
  have hm : (r:ℝ)/8 ≤ massBand (t^2) T := by
    unfold T J massBand
    rw [pow_mul]
    exact many_bands (by omega) r
  have hl := max_le_iff.mp (h1.2.trans hm)
  have hg := scarce_small (by omega : 1 ≤ T) (h1.1.trans hm) hl.1
    (by rw [mul_comm];exact (div_le_iff₀ he).mp hl.2)
  have hu : ((range (T^8) \ eligible (t^2) T a o).card:ℝ) ≤
      (T:ℝ)^7 + (scarce (t^2) T (2*T^8) a).card := by
    exact_mod_cast eligible_missing (Y:=t^2) (a:=a) hs.facts.2.2.2.1
  have hc := hR.le.trans (show (R:ℝ) ≤ T by exact_mod_cast (by omega : R ≤ T))
  have hd := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hc) (by positivity : (0:ℝ) ≤ (T:ℝ)^7)
  change _ ≤ 2*ε*(t^J:ℝ)^8
  rw [← Nat.cast_pow]
  change _ ≤ 2*ε*(T:ℝ)^8
  linarith only [hu,hd,hg]

lemma Scale.isolates (h : Scale T L Y s o) (hn : T^7 ≤ n)
    (hr : r ∈ factors Y T (n+1+o)) :
    let l := (n+1+o)/r
    Isolates L r l ∧ T^6 < l ∧ r*l = n+1+o := by
  obtain ⟨hr,hd⟩ := mem_filter.mp hr
  obtain ⟨hp,hy,hT⟩ := mem_band.mp hr
  have he := Nat.mul_div_cancel' hd
  have hl : T^6 < (n+1+o)/r := by
    by_contra! hle
    have hh := Nat.mul_le_mul hT hle
    rw [← pow_succ' T 6,he] at hh
    exact (show n+1+o ≤ T^7 from hh).not_gt (by omega)
  have hw := h.facts
  have hx := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hT) hw.2.1
  exact ⟨⟨hw.1,hp,h.low.trans_lt hy,by omega⟩,hl,he⟩

end
end NormalLambert
