module

public import Mathlib.Data.List.Induction
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PrimeWords
open List


variable {α : Type} [DecidableEq α]

/-- Number of ways to obtain a word by retaining some positions, in order. -/
def hits : List α → List α → ℕ
  | _, [] => 1
  | [], _::_ => 0
  | a::s, b::t => hits s (b::t) + if a = b then hits s t else 0

def Match (d : ℕ) (s t : List α) := ∀ w : List α, w.length ≤ d → hits s w = hits t w

variable {s t u v : List α} {d : ℕ}

theorem Match.refl (s : List α) (d : ℕ) : Match d s s := fun _ _ => rfl

theorem Match.symm (h : Match d s t) : Match d t s := fun w hw => (h w hw).symm

theorem Match.trans (h : Match d s t) (g : Match d t u) : Match d s u :=
  fun w hw => (h w hw).trans (g w hw)

theorem Match.left (h : Match d s t) (l : List α) : Match d (l++s) (l++t) := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rintro (_|⟨b,w⟩) hw
    · simp [hits]
    rw [List.cons_append,List.cons_append,hits,hits,ih _ hw,ih w (by simp at hw; omega)]


theorem Match.step_left (h : Match d s t) (l w : List α) (hw : w.length ≤ d+1) :
    hits (l++s) w + hits t w = hits (l++t) w + hits s w := by
  induction l with
  | nil => exact Nat.add_comm _ _
  | cons a l ih =>
    cases w with
    | nil => simp [hits]
    | cons b w =>
      rw [List.cons_append,List.cons_append,hits,hits,(h.left l) w (by simp at hw; omega)]
      omega


theorem hits_snoc (s w : List α) (a b : α) :
    hits (s++[a]) (w++[b]) = hits s (w++[b]) + if a = b then hits s w else 0 := by
  induction s generalizing w with
  | nil =>
    cases w with
    | nil => simp [hits]
    | cons x w =>
      have e : hits ([] : List α) (w++[b]) = 0 := by cases w <;> simp [hits]
      simp [hits,e]
  | cons x s ih =>
    cases w with
    | nil =>
      have ha := ih []
      simp only [nil_append,hits] at ha
      simp only [cons_append,nil_append,hits]
      omega
    | cons y w =>
      have ha := ih (y::w)
      rw [cons_append] at ha
      simp only [cons_append,hits,ha,ih w]
      split_ifs <;> omega

theorem Match.right (h : Match d s t) (l : List α) : Match d (s++l) (t++l) := by
  induction l using List.reverseRecOn with
  | nil => simpa
  | append_singleton l a ih =>
    intro w hw
    rw [← append_assoc,← append_assoc]
    induction w using List.reverseRecOn with
    | nil => simp [hits]
    | append_singleton w b =>
      rw [hits_snoc,hits_snoc,ih _ hw,ih w (by simp at hw; omega)]

theorem Match.step_right (h : Match d s t) (l w : List α) (hw : w.length ≤ d+1) :
    hits (s++l) w + hits t w = hits (t++l) w + hits s w := by
  induction l using List.reverseRecOn with
  | nil => simp [add_comm]
  | append_singleton l a ih =>
    rw [← append_assoc,← append_assoc]
    induction w using List.reverseRecOn with
    | nil => simp [hits]
    | append_singleton w b =>
      rw [hits_snoc,hits_snoc,(h.right l) w (by simp at hw; omega)]
      omega

theorem Match.comm (h : Match d s t) : Match (d+1) (s++t) (t++s) := by
  intro w hw
  have := h.step_left t w hw
  have := h.step_right t w hw
  omega

theorem Match.join (h : Match d s t) (g : Match d u v) : Match d (s++u) (t++v) :=
  (h.right u).trans (g.left t)

theorem Match.zero (s t : List α) : Match 0 s t := by
  rintro (_|⟨x,w⟩) hw
  · simp [hits]
  simp at hw

end PrimeWords
