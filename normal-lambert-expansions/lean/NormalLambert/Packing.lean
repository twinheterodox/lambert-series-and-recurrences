module
public import NormalLambert.Words
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
namespace NormalLambert
open LargeBases Finset
open scoped Classical
noncomputable section

variable {a c f g : Row} {n i j k q b m : ℕ} {x : ℝ}

/-- Pack points using their bin numbers. -/
lemma pack {ι : Type*} (U : Finset ι) (p : ι → ℝ) {r : ℝ} (hr : 0 < r) (M : ℕ)
    (h : ∀ a ∈ U, x ≤ p a ∧ p a ≤ x + M*r)
    (hu : ∀ a ∈ U, ∀ c ∈ U, p a < p c + r → p c < p a + r → a = c) :
    U.card ≤ M+1 := by
  let F := fun a => ⌊(p a - x)/r⌋₊
  have lo (a) (ha : a ∈ U) : F a * r ≤ p a - x := by
    exact (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (h a ha).1) hr.le))
  have hi (a) : p a - x < ((F a:ℝ) + 1) * r :=
    (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  calc
    U.card ≤ (range (M+1)).card := by
      apply card_le_card_of_injOn F
      · intro a ha
        have hm : (F a:ℝ) ≤ M := (mul_le_mul_iff_left₀ hr).mp (by linarith [(h a ha).2,lo a ha])
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (by exact_mod_cast hm))
      · intro a ha c hc he
        have h₁ := lo a ha
        have h₂ := hi a
        rw [he] at h₁ h₂
        exact hu a ha c hc (by linarith [lo c hc]) (by linarith [hi c])
    _ = M+1 := card_range _

lemma extend_order (hb : 2 ≤ b) (ha : Digits b a) (i : ℕ)
    (he : pref b a i + width b b i < pref b c i) :
    pref b a (i+1) + width b b (i+1) < pref b c (i+1) := by
  have hw := w_pos hb (Nat.succ_pos i)
  have hl : (a (i+1):ℝ) + 1 ≤ b := by exact_mod_cast ha.2 _
  rw [width_step hb] at he
  rw [pref_step,pref_step]
  nlinarith [mul_le_mul_of_nonneg_right hl hw.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (c (i+1))) hw.le]

lemma step_order (hb : 2 ≤ b) (he : cut n a = cut n c) (hl : a (n+1) < c (n+1)) :
    pref b a (n+1) + width b b (n+1) < pref b c (n+1) := by
  have hh : (a (n+1):ℝ) + 1 ≤ c (n+1) := by exact_mod_cast hl
  rw [pref_step,pref_step,pref_congr (b:=b) (cut_eq.mp he)]
  linarith [mul_le_mul_of_nonneg_right hh (w_pos hb (Nat.succ_pos n)).le,
    width_lt hb (Nat.succ_pos n)]

lemma ordered (hb : 2 ≤ b) (ha : Digits b a) (hc : Digits b c) (n : ℕ) :
    cut n a = cut n c ∨ pref b a n + width b b n < pref b c n ∨
      pref b c n + width b b n < pref b a n := by
  induction n with
  | zero =>
    left
    exact cut_eq.mpr (by intro i hi; rw [Nat.eq_zero_of_le_zero hi,ha.1,hc.1])
  | succ n ih =>
    rcases ih with he | hl | hl
    · rcases lt_trichotomy (a (n+1)) (c (n+1)) with h | h | h
      · exact .inr (.inl (step_order hb he h))
      · left
        apply cut_eq.mpr
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | h'
        · exact h
        · exact cut_eq.mp he i (by omega)
      · exact .inr (.inr (step_order hb he.symm h))
    · exact .inr (.inl (extend_order hb ha n hl))
    · exact .inr (.inr (extend_order hb hc n hl))

def options (b k : ℕ) (x : ℝ) (n : ℕ) (c : Row) : Finset Row :=
  (words b n).filter fun a => 0 ≤ x - pref b a n - b * pref b c n ∧
    x - pref b a n - b * pref b c n ≤ width b (b*k) n

lemma candidate (hb : 2 ≤ b) (ha : Digits b a) (hc : Digits k c)
    (hx : value (joinRow b a c) b = x) (n : ℕ) :
    cut n a ∈ options b k x n (cut n c) := by
  have h := pref_error hb (joined ha hc).2 n
  rw [hx,pref_join,← sub_sub] at h
  exact mem_filter.mpr ⟨ha.mem n,by rw [pref_cut,pref_cut]; exact h⟩

lemma few_options (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) (n : ℕ) (c : Row) :
    (options b k x n c).card ≤ 2*(b*k)+1 := by
  by_cases hn : n = 0
  · have h : (options b k x n c).card ≤ (words b n).card := card_filter_le _ _
    rw [size_words (by omega),hn,pow_zero] at h
    rw [hn]
    omega
  have bp : 0 < b := by omega
  apply pack _ (fun a => pref b a n) (x:=x-b*pref b c n-width b (b*k) n)
    (scale_pos hb n)
  · intro a ha
    have h := (mem_filter.mp ha).2
    have ht := width_bound hb (q:=b*k) (by nlinarith) (Nat.pos_of_ne_zero hn)
    push_cast at *
    constructor <;> linarith
  · intro a ha d hd h₁ h₂
    have wa := (mem_filter.mp ha).1
    have wd := (mem_filter.mp hd).1
    rcases ordered hb ((mem_words bp).mp wa).1 ((mem_words bp).mp wd).1 n with h|h|h
    · rwa [cut_word bp wa,cut_word bp wd] at h
    · linarith [width_gt hb n]
    · linarith [width_gt hb n]

end
end NormalLambert
