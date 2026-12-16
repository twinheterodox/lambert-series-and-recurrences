module

public import CoprimeSums.Selection
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

def exceptional (S : Set ℕ) (D : ℕ) := {n ∈ S | ¬ n.Coprime D.factorial}

def smallPrime (D n : ℕ) := (n.gcd D.factorial).minFac

theorem smallPrime_spec {S : Set ℕ} {D n : ℕ} (hn : n ∈ exceptional S D) :
    smallPrime D n ∈ Icc 1 D ∧ smallPrime D n ∣ n ∧ 1 < smallPrime D n := by
  have hp := Nat.minFac_prime (Nat.coprime_iff_gcd_eq_one.not.mp hn.2)
  have hd := Nat.minFac_dvd (n.gcd D.factorial)
  exact ⟨mem_Icc.mpr ⟨hp.pos, hp.dvd_factorial.mp (hd.trans (Nat.gcd_dvd_right _ _))⟩,
    hd.trans (Nat.gcd_dvd_left _ _), hp.one_lt⟩

theorem smallPrime_inj {S : Set ℕ} (hc : S.Pairwise Nat.Coprime) (D : ℕ) :
    Set.InjOn (smallPrime D) (exceptional S D) := by
  intro n hn m hm he
  by_contra h
  have hd := Nat.dvd_gcd (smallPrime_spec hn).2.1
    (show smallPrime D n ∣ m by rw [he]; exact (smallPrime_spec hm).2.1)
  rw [(hc hn.1 hm.1 h).gcd_eq_one] at hd
  exact (smallPrime_spec hn).2.2.not_ge (Nat.le_of_dvd Nat.one_pos hd)

theorem exceptional_finite {S : Set ℕ} (hc : S.Pairwise Nat.Coprime) (D : ℕ) :
    (exceptional S D).Finite :=
  Set.Finite.of_injOn (fun _ hi => (smallPrime_spec hi).1)
    (smallPrime_inj hc D) (Icc 1 D).finite_toSet

theorem exceptional_card {S : Set ℕ} (hc : S.Pairwise Nat.Coprime) (D : ℕ)
    (F : Finset ℕ) (hf : ∀ n ∈ F, n ∈ exceptional S D) : #F ≤ D :=
  (card_le_card_of_injOn (smallPrime D) (t := Icc 1 D)
    (fun n hn => (smallPrime_spec (hf n hn)).1)
    ((smallPrime_inj hc D).mono (fun _ hi => hf _ hi))).trans (by simp)

def divs (S : Set ℕ) (x : ℕ) := (Icc 1 x).filter fun i => i ∈ S ∧ i ∣ x

theorem mem_divs {n x : ℕ} {S : Set ℕ} (hx : 0 < x) :
    n ∈ divs S x ↔ n ∈ S ∧ n ∣ x := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.2 hx,Nat.le_of_dvd hx h.2⟩

theorem divs_le (S : Set ℕ) (x : ℕ) : #(divs S x) ≤ x :=
  (card_filter_le _ _).trans (by simp)

theorem large_divs {S : Set ℕ} (hc : S.Pairwise Nat.Coprime) {Z x k : ℕ}
    (hz : 1 < Z) (hx : 0 < x) (ha : x ≤ Z^k) :
    #((divs S x).filter fun i => Z < i) ≤ k := by
  let A := (divs S x).filter fun i => Z < i
  have hh {i} (hi : i ∈ A) : (i ∈ S ∧ i ∣ x) ∧ Z < i :=
    ⟨(mem_divs hx).mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hd : ∏ i ∈ A, i ∣ x := by
    refine prod_dvd_of_isRelPrime ?_ (fun _ hi => (hh hi).1.2)
    intro i hi j hj h d hd he
    exact isUnit_iff_dvd_one.mpr ((hc (hh hi).1.1 (hh hj).1.1 h).gcd_eq_one ▸ Nat.dvd_gcd hd he)
  apply (Nat.pow_le_pow_iff_right hz).mp
  calc
    Z ^ #A = ∏ _ ∈ A, Z := by simp
    _ ≤ ∏ i ∈ A, i := prod_le_prod fun _ hi => (hh hi).2.le
    _ ≤ Z^k := (Nat.le_of_dvd hx hd).trans ha

end CoprimeSums
