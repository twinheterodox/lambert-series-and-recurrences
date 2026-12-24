module

public import RareRepeats.LambertVariation.Labels

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

variable {K H Z t i j k a : ℕ} {T : Labels K H}

/-- The value one encodes an absent product. -/
structure Assignment (T : Labels K H) (Z t : ℕ) where
  v : ℕ → ℕ
  pos : ∀ i ∈ T.rows, 0 < v i
  large : ∀ i ∈ T.rows, Far Z (v i)
  pair : ∀ i ∈ T.rows, ∀ k ∈ T.rows, i ≠ k → (v i).Coprime (v k)
  cost : ∀ i ∈ T.rows, (v i).divisors.card ≤ 2^t

namespace Assignment

variable (V : Assignment T Z t)

def size := ∏ i ∈ T.rows, V.v i

theorem positive : 0 < V.size := prod_pos V.pos

theorem part (hi : i ∈ T.rows) : V.v i ∣ V.size := dvd_prod_of_mem _ hi

def aligned (a : ℕ) := ∀ i ∈ T.rows, a+T.s i (K+1) ≡ V.v i [MOD (V.v i)^2]

theorem align : ∃ a, V.aligned a := merge V.pos V.pair (fun i => T.s i (K+1)) V.v

theorem transfer {x : ℕ} (ha : V.aligned a) (hx : x ≡ a [MOD V.size^2]) : V.aligned x :=
  fun i hi => ((hx.of_dvd (pow_dvd_pow_of_dvd (V.part hi) 2)).add_right _).trans (ha i hi)

def spread (T : Labels K H) (Z : ℕ) :=
  ∀ i ∈ T.rows, ∀ k ∈ T.rows, ∀ j ∈ Icc 1 H,
    T.s i j ≤ T.s k (K+1) + Z ∧ T.s k (K+1) ≤ T.s i j + Z ∧
    (T.s i j = T.s k (K+1) → j = K+1 ∧ i=k)

theorem miss (ha : V.aligned a) (hz : spread T Z)
    (hi : i ∈ T.rows) (hk : k ∈ T.rows) (hj : j ∈ Icc 1 H)
    (he : j = K+1 → i ≠ k) : (a+T.s i j).gcd ((V.v k)^2) = 1 := by
  apply Nat.coprime_iff_gcd_eq_one.mp
  apply Nat.Coprime.pow_right
  apply Nat.coprime_of_dvd
  intro p hp hd hv
  obtain ⟨h1,h2,h3⟩ := hz i hi k hk j hj
  have e := (ha k hk).of_dvd (hv.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have e' := Nat.ModEq.add_left_cancel' a ((Nat.modEq_zero_iff_dvd.mpr hd).trans
    (e.trans (Nat.modEq_zero_iff_dvd.mpr hv)).symm)
  have h := h3 ((V.large _ hk).separate h1 h2 hp hv e')
  exact he h.1 h.2

def factor (i j : ℕ) := if j = K+1 then V.v i else 1

theorem early (ha : V.aligned a) (hz : spread T Z)
    (hi : i ∈ T.rows) (hj : j ∈ Icc 1 H) :
    (a+T.s i j).gcd (V.size^2) = V.factor i j := by
  rw [size,prod_gcd V.pair,factor]
  split
  · rename_i h
    subst j
    rw [prod_eq_single_of_mem i hi (fun _ hk hne => V.miss ha hz hi hk hj (fun _ => hne.symm))]
    exact prescribed (ha i hi)
  · rename_i h
    exact prod_eq_one fun _ hk => V.miss ha hz hi hk hj (fun he => (h he).elim)

theorem root (hi : i ∈ T.rows) (j : ℕ) : V.factor i j ∣ V.size := by
  unfold factor
  split
  · exact V.part hi
  · exact one_dvd _

end Assignment

theorem prod_cost {I : Finset ℕ} {m : ℕ → ℕ} {D : ℕ}
    (h : ∀ i ∈ I, (m i).divisors.card ≤ D) :
    (∏ i ∈ I, m i).divisors.card ≤ D^I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (Sieve.count_mul _ _).trans (Nat.mul_le_mul (h _ (mem_insert_self _ _))
      (ih fun k hk => h _ (mem_insert_of_mem hk)))

end LambertVariation.Congruence
