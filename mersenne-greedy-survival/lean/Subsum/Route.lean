module
public import Subsum.Truncate

@[expose] public section

noncomputable section
namespace Subsum
open Finset

inductive Route (m : ℕ) : ℕ → ℕ → ℕ → List ℕ → Prop where
| root (v s : ℕ) : Route m v s v []
| via {v i j s t d : ℕ} {l : List ℕ} : j ≤ s → m < i → i < v → 2 ≤ d →
    i*d = v+j → Route m i (s-j) t l → Route m v s t (d::l)

variable {m v s i j t Y Z d : ℕ} {l : List ℕ}

theorem Reach.route (h : Reach m v s t) : ∃ l, Route m v s t l := by
  induction h with
  | root => exact ⟨[],.root ..⟩
  | via hj hi _ ih =>
    obtain ⟨ha,hb,d,hd,he⟩ := child hi
    obtain ⟨l,hl⟩ := ih
    exact ⟨d::l,.via hj ha hb hd he hl⟩

theorem Route.back (h : Route m v s t l) : Reach m v s t := by
  induction h with
  | root => exact .root ..
  | via hj hm hi hd he _ ih =>
    exact .via hj (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hm,hi⟩,dvd_of_mul_right_eq _ he⟩) ih

theorem Route.prod_pos (h : Route m v s t l) : 0 < l.prod := by
  induction h with
  | root => simp
  | via _ _ _ hd _ _ ih => exact Nat.mul_pos (by omega) ih

theorem Route.all (h : Route m v s t l) : ∀ d ∈ l, 2 ≤ d := by
  induction h with
  | root => simp
  | via _ _ _ hd _ _ ih => simpa using And.intro hd ih

theorem Route.total (h : Route m v s t l) :
    v ≤ l.prod*t ∧ l.prod*t ≤ v + l.prod*s := by
  induction h with
  | root => simp
  | @via v i j s t d l hj _ _ hd he h ih =>
    rw [List.prod_cons,mul_assoc]
    have hu := Nat.mul_le_mul_left d ih.2
    rw [mul_add, mul_comm d i,he,← mul_assoc d l.prod (s-j),Nat.mul_sub] at hu
    have hp := h.prod_pos
    have hdj := Nat.le_mul_of_pos_left j (Nat.mul_pos (by omega : 0 < d) hp)
    have hh := Nat.mul_le_mul_left (d*l.prod) hj
    have hv := Nat.mul_le_mul_left d ih.1
    rw [mul_comm d i,he] at hv
    omega

theorem Route.small (h : Route m v s t l) (hv : m < v) (hs : s ≤ m) : l.prod ≤ v := by
  have ht := (h.back.bounds hv).1
  have hp := Nat.mul_le_mul_left l.prod (show s+1 ≤ t by omega)
  rw [Nat.mul_succ] at hp
  have := h.total.2
  omega

theorem Route.length_le (h : Route m v s t l) : l.length ≤ v := by
  induction h with
  | root => simp
  | via _ _ hi _ _ _ ih => simp only [List.length_cons]; omega

def mid (Y Z : ℕ) (l : List ℕ) : ℕ :=
  (l.filter fun d => decide (Y < d ∧ d ≤ Z)).prod

theorem mid_step (Y Z d : ℕ) (l : List ℕ) :
    mid Y Z (d::l) = (if Y < d ∧ d ≤ Z then d else 1)*mid Y Z l := by
  by_cases h : Y < d ∧ d ≤ Z <;> simp [mid,h]

theorem Route.mid_pos (h : Route m v s t l) (Y Z : ℕ) : 0 < mid Y Z l := by
  induction h with
  | root => simp [mid]
  | via _ _ _ hd _ _ ih =>
    rw [mid_step]; exact Nat.mul_pos (by split <;> omega) ih

inductive Smooth (Y : ℕ) : ℕ → Prop where
| one : Smooth Y 1
| step {b p : ℕ} : 2 ≤ b → b ≤ Y → Smooth Y p → Smooth Y (b*p)

theorem Smooth.pos {p : ℕ} (h : Smooth Y p) : 0 < p := by
  induction h with
  | one => exact Nat.one_pos
  | step hb _ _ ih => exact Nat.mul_pos (by omega) ih

theorem shift_div (v j a : ℕ) (ha : 0 < a) :
    v/a ≤ (v+j)/a ∧ (v+j)/a ≤ v/a+j := by
  refine ⟨Nat.div_le_div_right (by omega),?_⟩
  have hx := Nat.le_mul_of_pos_right j ha
  simpa [Nat.add_mul_div_right _ _ ha] using
    Nat.div_le_div_right (Nat.add_le_add_left hx v) (c:=a)

end Subsum
