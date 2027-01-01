module
public import NormalLambert.Trace
@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section
variable {a c d f g p : Row} {n i j k q b m L l r s v : ℕ} {x y : ℝ}

def score (b m L : ℕ) (x : ℝ) (p c : Row) (n : ℕ) :=
  window b (L+1) (predict b m L x p c) c n

lemma difference (b m L : ℕ) (x : ℝ) (p c d : Row) (n : ℕ) :
    score b m L x p c n - score b m L x p d n =
    ∑ j ∈ range (L+1), ((b:ℝ)*((c (n+j):ℝ)-d (n+j)) +
      ∑ u ∈ (n+j).properDivisors,
        ((assembled b m L x p c u:ℝ)-assembled b m L x p d u))*scale b j := by
  unfold score window
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sub_mul,coeff,coeff,sum_sub_distrib]
  unfold assembled
  push_cast
  ring

lemma Isolates.low (h : Isolates L r l) : 8*L < l := by
  nlinarith [h.prime.two_le,h.large]

lemma Isolates.early (h : Isolates L r l) : l+1+L < r*l := by
  nlinarith [h.low,h.positive,h.prime.two_le]

lemma from_free (hb : 2 ≤ b) (hm : L ≤ m) (h : Isolates L r l)
    (hd : Apart c d (l+1)) (x : ℝ) (p : Row) :
    score b m L x p c l - score b m L x p d l = (c (l+1):ℝ)-d (l+1) := by
  rw [difference]
  have e (j) (hj : j ≤ L) : (∑ u ∈ (l+j).properDivisors,
      ((assembled b m L x p c u:ℝ)-assembled b m L x p d u)) = 0 :=
    sum_eq_zero fun _ hu => by rw [unchanged hm hd (far h.positive h.low hj hu),sub_self]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr (by have := h.positive; omega))]
  · rw [e 1 h.positive,add_zero,scale,pow_one]
    have : (0:ℝ) < b := by linarith [one_lt hb]
    field_simp
  · intro j hj hne
    rw [e j (Nat.le_of_lt_succ (mem_range.mp hj)),hd (l+j) (by omega)]
    ring

lemma to_target (b : ℕ) (hm : L ≤ m) (h : Isolates L r l)
    (hd : Apart c d (l+1)) (x : ℝ) (p : Row) :
    score b m L x p c (r*l) - score b m L x p d (r*l) =
      (predict b m L x p c l:ℝ)-predict b m L x p d l := by
  rw [difference]
  have he := h.early
  have hl : l ∈ (r*l).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · rw [add_zero,hd (r*l) (by omega),sub_self,mul_zero,zero_add,scale,pow_zero,div_one,mul_one,
      sum_eq_single_of_mem l hl]
    · unfold assembled joinRow
      rw [hd l (by omega)]
      push_cast
      ring
    · intro u hu hne
      have ht : ¬Trace L (l+1) u := by
        intro ht
        exact hne (h.branch (n:=r*l) le_rfl (by omega) (Nat.zero_le L) hu ht).2.2
      rw [unchanged hm hd ht,sub_self]
  · intro j hj hne
    rw [hd (r*l+j) (by omega),sub_self,mul_zero,zero_add]
    apply mul_eq_zero_of_left
    apply sum_eq_zero
    intro u hu
    have ht : ¬Trace L (l+1) u := by
      intro ht
      exact hne (h.branch (n:=r*l) le_rfl (by omega)
        (Nat.le_of_lt_succ (mem_range.mp hj)) hu ht).2.1
    rw [unchanged hm hd ht,sub_self]

lemma after_target (b : ℕ) (hm : L ≤ m) (h : Isolates L r l) (hl : m < l)
    (hd : Apart c d (l+1)) (x : ℝ) (p : Row) (hn : r*l < n) (hu : n ≤ r*l+L) :
    predict b m L x p c n = predict b m L x p d n := by
  have he := h.early
  have eq : score b m L x p c n = score b m L x p d n := by
    apply sub_eq_zero.mp
    rw [difference]
    apply sum_eq_zero
    intro j hj
    rw [hd (n+j) (by omega),sub_self,mul_zero,zero_add]
    apply mul_eq_zero_of_left
    apply sum_eq_zero
    intro u h'
    have ht : ¬Trace L (l+1) u := by
      intro ht
      exact hn.ne' (h.branch hn.le hu (Nat.le_of_lt_succ (mem_range.mp hj)) h' ht).1
    rw [unchanged hm hd ht,sub_self]
  unfold score at eq
  rw [predict_next hm (by omega),predict_next hm (by omega),eq]

lemma move (hb : 2 ≤ b) (hm : L ≤ m) (hn : m < n) {u v : ℕ}
    (h : score b m L x p c n - score b m L x p d n = (u:ℝ)-v) :
    (predict b m L x p c n:ℤ) ≡ predict b m L x p d n + ((v:ℤ)-u) [ZMOD b] := by
  unfold score at h
  rw [predict_next hm hn,predict_next hm hn]
  apply digit_shift hb
  push_cast
  linarith

lemma shift (hb : 2 ≤ b) (hm : L ≤ m) (h : Isolates L r l) (hl : m < l)
    (hd : Apart c d (l+1)) (x : ℝ) (p : Row) :
    (predict b m L x p c (r*l):ℤ) ≡ predict b m L x p d (r*l) +
      ((c (l+1):ℤ)-d (l+1)) [ZMOD b] := by
  have hh := move hb hm hl (from_free hb hm h hd x p)
  have hh' := move hb hm (show m < r*l by have := h.early;omega) (to_target b hm h hd x p)
  refine hh'.trans ((Int.ModEq.refl _).add ?_)
  rw [Int.modEq_iff_dvd] at hh ⊢
  convert dvd_neg.mpr hh using 1
  ring

end
end NormalLambert
