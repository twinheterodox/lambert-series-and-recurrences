module
public import Mathlib

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

open Real

abbrev Row := ℕ → ℕ

def F (f : ℕ → ℕ) (n : ℕ) := ∑ d ∈ n.divisors, f d

def value (f : ℕ → ℕ) (b : ℕ) : ℝ := ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d-1)

def w (b n : ℕ) : ℝ := 1 / ((b:ℝ)^n - 1)

def scale (b n : ℕ) : ℝ := 1 / (b:ℝ)^n

def mass (b n : ℕ) : ℝ := ∑' j : ℕ, w b (n+(j+1))

structure Valid (D : ℕ) (a : Row) : Prop where
  start : ∀ i < 3, a i = 0
  bound : ∀ i, a i ≤ D

def Message (b : ℕ) (e : Row) := Valid (b-1) e

def carry (b : ℕ) (a : Row) : ℕ → ℕ
  | 0 => 0
  | n+1 => (F a n + carry b a n) / b

def read (b : ℕ) (a : Row) : Row := fun n => (F a n + carry b a n) % b

def Realizes (b D : ℕ) (e : Row) (x : ℝ) :=
  ∃ a, Valid D a ∧ read b a = e ∧ value a b = x

def Universal (b D : ℕ) (x : ℝ) :=
  ∀ e, Message b e → Realizes b D e x

def Before (n : ℕ) (a a' : Row) := ∀ i < n, a i = a' i

def Strategy (b D k : ℕ) (x : ℝ) :=
  ∃ rule : Row → Row,
    (∀ e, Message b e → Valid D (rule e) ∧ read b (rule e) = e ∧ value (rule e) b = x) ∧
    ∀ e e' n, Message b e → Message b e' → Before (n+k+1) e e' → rule e n = rule e' n

def Common (b D n : ℕ) (y : ℝ) : Prop :=
  ((b:ℝ)-1)*mass b n ≤ y ∧ y ≤ ((D:ℝ)+1-b)*mass b n

def cap (b : ℕ) := b^2+b-2

def delta (b : ℕ) : ℝ := ((b:ℝ)-1)^4 / (90*(b:ℝ)^6*log b)

def growth (b m : ℕ) : ℝ := (b:ℝ)^((1-delta b)*(m:ℝ))

abbrev Prefix (m : ℕ) := Fin m → ℕ

def word (m : ℕ) (e : Row) : Prefix m := fun i => e (i.val+3)

def MsgCover (b D m : ℕ) (x : ℝ) (s : Finset (Prefix m)) :=
  ∀ a, Valid D a → value a b ∈ Set.Icc x (x+scale b m) → word m (read b a) ∈ s

def RealCover (b D m : ℕ) (e : Row) (s : Finset ℝ) :=
  ∀ a, Valid D a → word m (read b a) = word m e →
    ∃ y ∈ s, value a b ∈ Set.Icc y (y+scale b m)

def msgNumber (b D : ℕ) (x : ℝ) (m : ℕ) :=
  sInf {n : ℕ | ∃ s : Finset (Prefix m), #s = n ∧
    ∀ a, Valid D a → value a b = x → word m (read b a) ∈ s}

def realNumber (b D : ℕ) (e : Row) (m : ℕ) :=
  sInf {n : ℕ | ∃ s : Finset ℝ, #s = n ∧
    ∀ a, Valid D a → read b a = e → ∃ y ∈ s, value a b ∈ Set.Icc y (y+scale b m)}

def upperBox (b : ℕ) (count : ℕ → ℕ) :=
  limsup (fun m => log (count m) / ((m:ℝ)*log b)) atTop

theorem binary (D : ℕ) :
    (Universal 2 D (1/2) ↔ 4 ≤ D) ∧ (Strategy 2 D 1 (1/2) ↔ 4 ≤ D) ∧
    (Strategy 2 D 0 (1/2) ↔ 5 ≤ D) := by
  sorry

theorem binary_sparse :
    0 < delta 2 ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≥ 1, ∃ s : Finset (Prefix m),
      (∀ a, Valid 3 a → value a 2 = 1/2 → word m (read 2 a) ∈ s) ∧
      (#s:ℝ) ≤ C * (2:ℝ)^((1-delta 2)*(m:ℝ)) := by
  sorry

theorem threshold {b D : ℕ} (hb : 2 ≤ b) :
    (Universal b D (1/b) ↔ b^2 ≤ D) ∧ (Strategy b D 1 (1/b) ↔ b^2 ≤ D) := by
  sorry

theorem intervals {b D : ℕ} {e : Row} (hb : 2 ≤ b) (hD : b^2 ≤ D) (he : Message b e) :
    ∃ l u, Valid D l ∧ Valid D u ∧ read b l = e ∧ read b u = e ∧
      (∀ i ≥ 3, l i < b) ∧ (∀ i ≥ 3, D+1-b ≤ u i) ∧
      ∀ x, Realizes b D e x ↔ value l b ≤ x ∧ x ≤ value u b := by
  sorry

theorem universal_iff {b D : ℕ} {x : ℝ} (hb : 2 ≤ b) (hD : b^2 ≤ D) : Universal b D x ↔ Common b D 2 x := by
  sorry

theorem strategy_iff {b D k : ℕ} {x : ℝ} (hb : 2 ≤ b) (hD : b^2 ≤ D) (hk : k = 0 → b^2+b ≤ D+1) :
    Strategy b D k x ↔ Common b D 2 x := by
  sorry

theorem uniform_bounds {b : ℕ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D < b^2, ∀ m ≥ 1,
      (∀ x, ∃ s, MsgCover b D m x s ∧ (#s:ℝ) ≤ C * growth b m) ∧
      (∀ e, Message b e → ∃ s, RealCover b D m e s ∧ (#s:ℝ) ≤ C * growth b m) := by
  sorry

theorem dimensions {b D : ℕ} (hb : 2 ≤ b) (hd : D < b^2) :
    0 < delta b ∧
    (∀ x, upperBox b (msgNumber b D x) ≤ 1-delta b) ∧
    (∀ e, Message b e → upperBox b (realNumber b D e) ≤ 1-delta b) := by
  sorry

theorem online_all {b D : ℕ} (hb : 2 ≤ b) :
    (∀ x, Common b (b^2) 2 x → Strategy b D 0 x) ↔ b^2+b-1 ≤ D := by
  sorry

theorem unit_online {b : ℕ} (hb : 2 ≤ b) :
    (∀ D, Strategy b D 0 (1/b) → cap b ≤ D) ∧ Strategy b (b^2+b-1) 0 (1/b) := by
  sorry

theorem online_minima (D : ℕ) :
    (Strategy 2 D 0 (1/2) ↔ 5 ≤ D) ∧ (Strategy 3 D 0 (1/3) ↔ 11 ≤ D) ∧
    (Strategy 4 D 0 (1/4) ↔ 19 ≤ D) := by
  sorry

end
end OppositeCarries
