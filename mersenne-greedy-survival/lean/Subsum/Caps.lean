module
public import Subsum.Tail

@[expose] public section

noncomputable section
namespace Subsum
open Finset

def DivCount (v c : ℕ) : Prop := #v.divisors = c

theorem divOne : DivCount 1 1 := by simp [DivCount]

theorem divStep {p v c : ℕ} (k : ℕ) (hp : p.Prime) (h : p.gcd v = 1)
    (hd : DivCount v c) : DivCount (p^k*v) ((k+1)*c) := by
  have hc : Nat.Coprime p v := h
  unfold DivCount at hd ⊢
  rw [(hc.pow_left k).card_divisors_mul,Nat.divisors_prime_pow hp,card_map,card_range,hd]

def lows (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => lows v n + (v % n == 0).toNat

theorem lows_eq (v n : ℕ) : lows v n = #((range n).filter (· ∣ v)) := by
  induction n with
  | zero => simp [lows]
  | succ n ih =>
    rw [lows,ih,range_add_one,filter_insert]
    by_cases h : n ∣ v
    · rw [ite_eq_left h,card_insert_of_notMem (by simp)]
      simp [Nat.mod_eq_zero_of_dvd h]
    · rw [ite_eq_right h]
      simp [show v % n ≠ 0 from mt Nat.dvd_of_mod_eq_zero h]

theorem divisorCap {v c : ℕ} (hv : 32 < v) (hd : DivCount v c) :
    Cap v (c - (lows v 33 + 1)) := by
  intro A ha
  let S := (range 33).filter (· ∣ v)
  have h1 : Disjoint (hits A v) S := by
    rw [disjoint_left]
    intro d hd hs
    exact (ha d (mem_filter.mp hd).1).1.not_ge
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1))
  have h2 : v ∉ hits A v ∪ S := by
    intro hh
    rcases mem_union.mp hh with hh|hh
    · exact (ha _ (mem_filter.mp hh).1).2.false
    · exact hv.not_ge (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hh).1))
  have hs : insert v (hits A v ∪ S) ⊆ v.divisors := by
    intro d hh
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    rcases mem_insert.mp hh with rfl|hh
    · exact dvd_refl _
    rcases mem_union.mp hh with hh|hh <;> exact (mem_filter.mp hh).2
  have ht := card_le_card hs
  unfold DivCount at hd
  rw [card_insert_of_notMem h2,card_union_of_disjoint h1,hd] at ht
  rw [lows_eq]
  change #(hits A v) ≤ c - (#S+1)
  omega

end Subsum
