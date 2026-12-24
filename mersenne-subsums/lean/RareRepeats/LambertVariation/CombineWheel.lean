module

public import RareRepeats.LambertVariation.Guard
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

variable {u v w a g x y : ℕ}

theorem guard_square (h : g ∣ w) : Guard g (w^2) := by
  intro p hp hd
  rw [sq]
  exact Nat.mul_dvd_mul h (hp.dvd_of_dvd_pow hd)

theorem split (h : u.Coprime v) (x : ℕ) :
    x.gcd ((u*v)^2) = x.gcd (u^2) * x.gcd (v^2) := by
  rw [mul_pow,((h.pow_left 2).pow_right 2).gcd_mul]

theorem prod_gcd {I : Finset ℕ} {m : ℕ → ℕ}
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (m i).Coprime (m j)) (x : ℕ) :
    x.gcd ((∏ i ∈ I, m i)^2) = ∏ i ∈ I, x.gcd ((m i)^2) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hh : (m i).Coprime (∏ j ∈ I, m j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj => h _ (mem_insert_self _ _)
        _ (mem_insert_of_mem hj) (by rintro rfl;contradiction)
    rw [prod_insert hi,prod_insert hi,split hh,ih]
    exact fun j hj k hk => h j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)

theorem merge {I : Finset ℕ} {m : ℕ → ℕ}
    (hp : ∀ i ∈ I, 0 < m i) (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (m i).Coprime (m j))
    (k t : ℕ → ℕ) :
    ∃ a : ℕ, ∀ i ∈ I, a+k i ≡ t i [MOD (m i)^2] := by
  choose! b hb using fun i hi => offset ((m i)^2) (k i) (t i) (by have := hp i hi;positivity)
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset b (fun i => (m i)^2) I
    (fun i hi => by have := hp i hi;positivity)
    (fun i hi j hj hn => ((h i hi j hj hn).pow_left _).pow_right _)
  exact ⟨a,fun i hi => ((ha i hi).add_right _).trans (hb i hi)⟩

theorem invertible (h : x ≡ v [MOD u^2]) (hc : v.Coprime u) :
    x.gcd (u^2) = 1 :=
  h.gcd_eq.trans (hc.pow_right 2)

theorem prescribed (h : x ≡ u [MOD u^2]) : x.gcd (u^2) = u :=
  h.gcd_eq.trans (Nat.gcd_eq_left (dvd_pow_self _ (by decide : 2 ≠ 0)))

end LambertVariation.Congruence
