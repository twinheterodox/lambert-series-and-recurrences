module

public import PrimeWords.Order
public import Mathlib.NumberTheory.Divisors

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


/-- Bounded integer support on locally finite composite exponents. -/
structure Sparse (f : ℕ → ℤ) (R C : ℕ) : Prop where
  composite : ∀ e, f e ≠ 0 → 1 < e ∧ ¬e.Prime
  order : ∀ e, f e ≠ 0 → e.primeFactorsList.length ≤ R
  weight : ∀ e, |f e| ≤ C
  finite : ∀ p : ℕ, p.Prime → {e : ℕ | p ∣ e ∧ f e ≠ 0}.Finite

def Protect (f : ℕ → ℤ) (L D : ℕ) :=
  ∀ e, f e ≠ 0 → ∀ p ∈ e.primeFactors, p ≤ L → e ≤ D

variable {f : ℕ → ℤ} {R C : ℕ}

theorem Sparse.bound (h : Sparse f R C) (L : ℕ) : ∃ D ≥ L, Protect f L D := by
  let F := {p : ℕ | p ≤ L ∧ p.Prime}
  have hf : F.Finite := (Set.finite_Iic L).subset fun _ hp => hp.1
  have hv := hf.biUnion (t:=fun p => {e : ℕ | p ∣ e ∧ f e ≠ 0}) (fun p hp => h.finite p hp.2)
  obtain ⟨D,hD⟩ := hv.bddAbove
  refine ⟨max L D,le_max_left ..,fun e he p hp hl => ?_⟩
  obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (hD (Set.mem_iUnion₂.mpr ⟨p,⟨hl,pr⟩,pd,he⟩)).trans (le_max_right ..)

theorem Sparse.power (h : Sparse f R C) {e N : ℕ} (he : f e ≠ 0)
    (pr : ∀ p ∈ e.primeFactors, p ∣ N) : e ∣ N^R := by
  have hn : e ≠ 0 := (Nat.one_lt_iff_ne_zero_and_ne_one.mp (h.composite e he).1).1
  have per (l : List ℕ) (hv : ∀ p ∈ l, p ∣ N) : l.prod ∣ N^l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_dvd_mul (hv p (by simp)) (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)))
  have ht : e.primeFactorsList.prod ∣ N^R :=
    (per _ (fun p hp => pr p (Nat.mem_primeFactors.mpr
      ⟨((Nat.mem_primeFactorsList hn).mp hp).1,((Nat.mem_primeFactorsList hn).mp hp).2,hn⟩))).trans
      (pow_dvd_pow _ (h.order _ he))
  rwa [Nat.prod_primeFactorsList hn] at ht

theorem Protect.above {L D e p : ℕ} (h : Protect f L D)
    (he : f e ≠ 0) (hp : p ∈ e.primeFactors) (hd : D < p) :
    ∀ q ∈ e.primeFactors, L < q := by
  intro q hq
  exact lt_of_not_ge fun hu => hd.not_ge
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.mem_primeFactors.mp hp).2.1).trans (h _ he _ hq hu))

def contribution (f : ℕ → ℤ) (y : ℕ) : ℤ := ∑ e ∈ y.divisors, f e

def touch (S : Finset ℕ) (e : ℕ) := ∃ p ∈ e.primeFactors, p ∈ S

open scoped Classical

def inside (S : Finset ℕ) (f : ℕ → ℤ) (e : ℕ) := if touch S e then f e else 0
def away (S : Finset ℕ) (f : ℕ → ℤ) (e : ℕ) := if touch S e then 0 else f e

theorem split_value (S : Finset ℕ) (f : ℕ → ℤ) (y : ℕ) :
    contribution f y = contribution (inside S f) y + contribution (away S f) y := by
  rw [contribution,contribution,contribution,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold inside away
  split <;> simp

theorem contribution_congr {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ∀ e, f e ≠ 0 → (e ∣ x ↔ e ∣ y)) :
    contribution f x = contribution f y := by
  have hs : x.divisors.filter (fun e => f e ≠ 0) = y.divisors.filter fun e => f e ≠ 0 := by
    ext e
    by_cases he : f e = 0
    · simp [he]
    simp [Nat.mem_divisors,he,hx.ne',hy.ne',h e he]
  unfold contribution
  rw [← sum_filter_of_ne (p:=fun e => f e ≠ 0) (fun _ _ he => he),hs]
  exact sum_filter_of_ne fun _ _ he => he

end PrimeWords
