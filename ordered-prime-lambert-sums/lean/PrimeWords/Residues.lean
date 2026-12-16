module

public import PrimeWords.Applications
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type} {χ : ℕ → Option α} {b : ℕ}
open scoped Classical

/-- All nontrivial rational finite combinations of nonempty words. -/
theorem nontrivial (hb : 2 ≤ b) (hc : Rich χ)
    (I : Finset (List α)) (q : List α → ℚ) (hn : ∀ x ∈ I, x ≠ [])
    (hx : ∃ x ∈ I, q x ≠ 0) :
    Irrational (∑ x ∈ I, (q x:ℝ)*ordered χ b x) := by
  rintro ⟨r,hr⟩
  obtain ⟨x,hm,he⟩ := hx
  exact he (((joint_rationality hb hc Sparse.zero I q hn).mp
    ⟨r,by rw [lambert_zero,add_zero,hr]⟩).1 _ hm)

def binary (p : ℕ) : Option Bool :=
  if p%4 = 1 then some true else if p%4 = 3 then some false else none

theorem binary_rich : Rich binary := by
  intro c
  cases c with
  | false =>
    apply (Nat.infinite_setOfPred_prime_and_modEq (q:=4) (a:=3) (by decide) (by decide)).mono
    intro p hp
    have he : p%4 = 3 := hp.2
    exact ⟨hp.1,by simp [binary,he]⟩
  | true =>
    apply (Nat.infinite_setOfPred_prime_and_modEq (q:=4) (a:=1) (by decide) (by decide)).mono
    intro p hp
    have he : p%4 = 1 := hp.2
    exact ⟨hp.1,by simp [binary,he]⟩

theorem modulo_four :
    Irrational (ordered binary 2 [true,false] - ordered binary 2 [false,true]) :=
  red_blue (by decide) binary_rich (by decide)

def residues (m p : ℕ) : Option {a : ℕ // a < m ∧ a.Coprime m} :=
  if h : p%m < m ∧ (p%m).Coprime m then some ⟨p%m,h⟩ else none

theorem residues_rich {m : ℕ} (hm : 0 < m) : Rich (residues m) := by
  intro a
  apply (Nat.infinite_setOfPred_prime_and_modEq hm.ne' a.property.2).mono
  intro p hp
  have he : p%m = a.val := Eq.trans (show p%m = a.val%m from hp.2) (Nat.mod_eq_of_lt a.property.1)
  refine ⟨hp.1,?_⟩
  have hh : p%m < m ∧ (p%m).Coprime m := he.symm ▸ a.property
  rw [residues,dite_eq_left hh]
  exact congrArg some (Subtype.ext he)

theorem arithmetic_words (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m) :
    LinearIndependent ℚ (family (residues m) b) :=
  independent hb (residues_rich hm)

end PrimeWords
