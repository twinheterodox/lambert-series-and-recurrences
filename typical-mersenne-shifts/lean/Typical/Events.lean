module
public import Typical.Width

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

abbrev Label := Σ k : ℕ, Fin (2^k)
def v (l : Label) := 3 * deficit l.1 l.2
def bits (m : ℕ) (l : Label) := word (m+l.1) l.2
def event (m : ℕ) (l : Label) :=
  {t ∈ shifts | loss (t * u m) 1 (m+l.1) (bits m l)}

variable (m : ℕ) (l : Label)

lemma bits_last : last (bits m l) (m+l.1) := by
  apply word_last
  exact lt_of_lt_of_le l.2.isLt (Nat.pow_le_pow_right (by decide) (by omega))

lemma v_range : v l ∈ Set.Ioo (0:ℝ) 3 := by
  have a : (l.2.val : ℝ) + 1 ≤ 2^l.1 := by exact_mod_cast l.2.isLt
  unfold v deficit u
  constructor
  · positivity
  · rw [pow_succ]
    field_simp
    linarith

lemma v_ne : v l ≠ 2 := by
  intro h
  unfold v deficit u at h
  field_simp at h
  have a : 3 * (2*l.2.val+1) = 2 * 2^(l.1+1) := by exact_mod_cast h
  have odd : Odd (3 * (2*l.2.val+1)) := by
    exact (by decide : Odd 3).mul ⟨_,rfl⟩
  exact (Nat.not_even_iff_odd.mpr odd) (a.symm ▸ even_two_mul _)

lemma v_unique (l k : Label) (h : v l = v k) : l = k := by
  have cmp (a b : Label) (e : v a = v b) : b.1 ≤ a.1 := by
    by_contra! lt
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a.1+1 ≤ b.1 from lt)
    unfold v deficit u at e
    rw [show b.1+1 = a.1+1+(d+1) by omega,pow_add _ (a.1+1) (d+1)] at e
    field_simp at e
    have eq : (2*a.2.val+1) * 2^(d+1) = 2*b.2.val+1 := by exact_mod_cast e
    rw [pow_succ,← mul_assoc] at eq
    omega
  have p := le_antisymm (cmp k l h.symm) (cmp l k h)
  rcases l with ⟨a,r⟩
  rcases k with ⟨b,s⟩
  change a = b at p
  subst b
  simp only [v,deficit] at h
  have e := mul_right_cancel₀ (up _).ne' (mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) h)
  have : r = s := Fin.ext (by exact_mod_cast (show (r.val:ℝ) = s.val by linarith))
  rw [this]

lemma bits_value : value 0 (bits m l) = 1 - u m * (v l / 3) := by
  have a : l.2.val < 2^(m+l.1) :=
    lt_of_lt_of_le l.2.isLt (Nat.pow_le_pow_right (by decide) (by omega))
  rw [bits, word_value a, v,deficit,deficit,add_assoc,uadd m]
  ring

lemma bits_deficit : 0 ≤ 1 - value 0 (bits m l) ∧ 1 - value 0 (bits m l) ≤ u m := by
  rw [bits_value]
  constructor <;> nlinarith [(v_range l).1,(v_range l).2,up m]

lemma q_shift : q (m+l.1) = u m * q l.1 := by rw [q,q,add_assoc,uadd m]

lemma miss_eq (hm : 4 ≤ m) : miss m = ⋃ l : Label, event m l := by
  ext t
  simp only [miss,event,Set.mem_ofPred_eq,Set.mem_iUnion]
  constructor
  · rintro ⟨ht,h⟩
    rw [← one_mul (u m)] at h
    obtain ⟨n,A,ha,hl⟩ := (scale_loss ht m ⟨zero_lt_one,le_rfl⟩).mp h
    obtain ⟨r,hr,rfl⟩ := has_word ha
    have a := near_one ht hm hl
    rw [word_value hr] at a
    have lt : m ≤ n := by
      by_contra! lt
      have z := anti (show n+1 ≤ m from lt)
      unfold deficit at a
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (up (n+1)).le]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt
    have e : r < 2^k := by
      unfold deficit at a
      rw [add_assoc, uadd m] at a
      have j : ((r:ℝ)*2+1) * u (k+1) < 1 := by
        apply lt_of_mul_lt_mul_left _ (up m).le
        linarith
      unfold u at j
      rw [pow_succ] at j
      field_simp at j
      exact_mod_cast (show (r:ℝ) < 2^k by linarith)
    exact ⟨⟨k,⟨r,e⟩⟩,ht,hl⟩
  · rintro ⟨j,ht,h⟩
    refine ⟨ht,?_⟩
    rw [← one_mul (u m)]
    exact (scale_loss ht m ⟨zero_lt_one,le_rfl⟩).mpr ⟨_,_,bits_last m j,h⟩

end Typical
