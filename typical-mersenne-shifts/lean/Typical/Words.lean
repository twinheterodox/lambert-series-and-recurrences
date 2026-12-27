module
public import Typical.Scale

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

/-- For bit n the terminating binary expansion is indexed backwards
by r, so that the deficit at zero is (2r+1) / 2^(n+1). -/
def push (b : Bool) (A : Bits) : Bits
  | 0 => b
  | j+1 => A j

def word : ℕ → ℕ → Bits
  | 0, _ => push true (fun _ => false)
  | n+1, r => if r < 2^n then push true (word n r)
                           else push false (word n (r - 2^n))

def deficit (n r : ℕ) : ℝ := (2 * (r:ℝ) + 1) * u (n+1)

theorem word_last {n r : ℕ} (hr : r < 2^n) : last (word n r) n := by
  induction n generalizing r with
  | zero =>
    refine ⟨rfl,?_⟩
    rintro (_|j) hj
    · omega
    · rfl
  | succ n ih =>
    have a (b : Bool) (j : ℕ) (h : j < 2^n) : last (push b (word n j)) (n+1) := by
      refine ⟨(ih h).1,?_⟩
      rintro (_|i) hi
      · omega
      · exact (ih h).2 i (by omega)
    rw [pow_succ] at hr
    rw [word]
    split
    · exact a _ _ ‹_›
    · exact a _ _ (by omega)

theorem has_word {A : Bits} {n : ℕ} (h : last A n) :
    ∃ r < 2^n, A = word n r := by
  induction n generalizing A with
  | zero =>
    refine ⟨0,by decide,?_⟩
    funext i
    cases i with
    | zero => exact h.1
    | succ i => exact h.2 (i+1) (by omega)
  | succ n ih =>
    have h' : last (fun i => A (i+1)) n :=
      ⟨h.1,fun i hi => h.2 _ (by omega)⟩
    obtain ⟨r,hr,e⟩ := ih h'
    have e' : A = push (A 0) (word n r) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact congrFun e i
    rw [pow_succ]
    cases a : A 0
    · refine ⟨2^n+r, by omega, ?_⟩
      rw [word,ite_eq_right (by omega : ¬ 2^n+r < 2^n), Nat.add_sub_cancel_left]
      rwa [a] at e'
    · exact ⟨r,by omega,by rw [word,ite_eq_left hr,← a]; exact e'⟩

lemma w0 (i : ℕ) : w 0 i = u (i+1) := by simp [w,u]

lemma val_push (b : Bool) (A : Bits) :
    value 0 (push b A) = (if b then (1:ℝ)/2 else 0) + value 0 A / 2 := by
  have f := wt (s:=0) (by norm_num)
  change mass _ _ = _ + mass _ _ / _
  rw [mass,(f.selected _).tsum_eq_zero_add,mass,← tsum_div_const]
  congr 1
  · simp [pick,w0,push,u]
  · apply tsum_congr
    intro i
    simp only [pick,push,w0,ite_div,zero_div]
    have e := step (i+1)
    split <;> linarith

lemma word_value {n r : ℕ} (hr : r < 2^n) :
    value 0 (word n r) = 1 - deficit n r := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by norm_num at hr; omega
    subst r
    rw [word,val_push]
    norm_num [value,deficit,u]
  | succ n ih =>
    rw [word]
    rw [pow_succ] at hr
    split
    · rename_i h
      rw [val_push,ih h]
      simp only [deficit,↓reduceIte]
      rw [step (n+1)]
      ring
    · rename_i h
      rw [val_push,ih (by omega : r-2^n < 2^n)]
      simp only [deficit, Bool.false_eq_true,↓reduceIte,Nat.cast_sub (not_lt.mp h),
        Nat.cast_pow,Nat.cast_ofNat,u,pow_succ]
      field_simp
      ring

end Typical
