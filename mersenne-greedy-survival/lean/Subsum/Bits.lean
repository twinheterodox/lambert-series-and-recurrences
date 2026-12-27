module
public import Subsum.Reading

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {A B : Finset ℕ} {i L : ℕ}

def piece (A : Finset ℕ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | L+1 => (pulse A i + piece A (i+1) L)/2

theorem piece_bounds (A : Finset ℕ) (i L : ℕ) :
    0 ≤ piece A i L ∧ piece A i L ≤ 1-u L := by
  induction L generalizing i with
  | zero => simp [piece,u]
  | succ L ih =>
    have h := ih (i+1)
    rw [piece,pulse]
    split <;> constructor <;> linarith [ustep L]

theorem piece_add (A : Finset ℕ) (i L k : ℕ) :
    piece A i (L+k) = piece A i L + u L * piece A (i+L) k := by
  induction L generalizing i with
  | zero => simp [piece,u]
  | succ L ih =>
    rw [Nat.succ_add,piece,ih,piece,show i+1+L = i+L.succ by omega,ustep L]
    ring

theorem piece_eq (he : ∀ j ∈ Ico i (i+L), j ∈ A ↔ j ∈ B) :
    piece A i L = piece B i L := by
  induction L generalizing i with
  | zero => rfl
  | succ L ih =>
    rw [piece,piece,show pulse A i = pulse B i by simp only [pulse,he i (mem_Ico.mpr ⟨le_rfl,by omega⟩)],
      ih (i:=i+1) fun j hj => he j (by simp only [mem_Ico] at *; omega)]

theorem piece_close (he : |piece A i L - piece B i L| < u L) :
    ∀ j ∈ Ico i (i+L), j ∈ A ↔ j ∈ B := by
  induction L generalizing i with
  | zero => simp
  | succ L ih =>
    rw [piece,piece,abs_lt] at he
    have ha := piece_bounds A (i+1) L
    have hb := piece_bounds B (i+1) L
    have hs : i ∈ A ↔ i ∈ B := by
      unfold pulse at he
      by_cases h : i ∈ A <;> by_cases g : i ∈ B <;> simp [h,g] at he ⊢ <;>
        linarith [ustep L]
    simp only [pulse,hs] at he
    intro j hj
    by_cases h : j = i
    · exact h.symm ▸ hs
    · exact ih (i:=i+1) (abs_lt.mpr (by constructor <;> linarith [ustep L])) j
        (by simp only [mem_Ico] at *; omega)

def words (D : ℕ) := (Icc 1 D).powerset
theorem words_card (D : ℕ) : #(words D) = 2^D := by simp [words]
theorem words_mem : A ∈ words L ↔ A ⊆ Icc 1 L := mem_powerset

end Subsum
