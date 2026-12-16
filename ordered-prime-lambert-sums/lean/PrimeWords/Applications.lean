module

public import PrimeWords.Independence
public import Mathlib.Data.Nat.Prime.Nth

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


open scoped Classical
variable {α : Type} {χ : ℕ → Option α} {b C R : ℕ} {f : ℕ → ℤ}

theorem signed_criterion (hb : 2 ≤ b) (hf : Sparse f R C) :
    (∃ r : ℚ, lambert b f = r) ↔ (Function.support f).Finite := by
  have hr : Rich (fun _ => (none : Option Empty)) := fun a => nomatch a
  simpa using joint_rationality hb hr hf ∅ (fun _ => 0) (by simp)

def flag (A : Set ℕ) (m : ℕ) : ℤ := if m ∈ A then 1 else 0

theorem flag_support (A : Set ℕ) : Function.support (flag A) = A := by
  ext m
  by_cases hm : m ∈ A <;> simp [Function.mem_support,flag,hm]

theorem flag_small (A : Set ℕ) (m : ℕ) : |flag A m| ≤ (↑(1:ℕ):ℤ) := by
  unfold flag;split <;> simp

theorem difference_criterion (hb : 2 ≤ b) (A B : Set ℕ)
    (hc : ∀ m ∈ symmDiff A B, 1 < m ∧ ¬m.Prime)
    (hr : ∀ m ∈ symmDiff A B, m.primeFactorsList.length ≤ R)
    (hl : ∀ p : ℕ, p.Prime → {m : ℕ | p ∣ m ∧ m ∈ symmDiff A B}.Finite) :
    (∃ r : ℚ, lambert b (flag A) - lambert b (flag B) = r) ↔ (symmDiff A B).Finite := by
  let g := fun m => flag A m - flag B m
  have he (m) : g m ≠ 0 ↔ m ∈ symmDiff A B := by
    by_cases ha : m ∈ A <;> by_cases hb : m ∈ B <;> simp [g,flag,ha,hb,Set.mem_symmDiff]
  have h : Sparse g R 2 := by
    refine ⟨fun m hm => hc m ((he _).mp hm),fun m hm => hr m ((he _).mp hm),?_,?_⟩
    · intro m
      exact (abs_sub ..).trans ((add_le_add (flag_small A m) (flag_small B m)).trans (by norm_num))
    exact fun p hp => (hl _ hp).subset fun m hm => ⟨hm.1,(he _).mp hm.2⟩
  have hv : Function.support g = symmDiff A B := Set.ext he
  rw [← hv,← signed_criterion hb h]
  have hsub : lambert b (flag A) - lambert b (flag B) = lambert b g := by
    unfold lambert
    rw [← (expansion hb (flag_small A)).1.tsum_sub (expansion hb (flag_small B)).1]
    simp only [g,Int.cast_sub,sub_div]
  rw [hsub]

theorem pair_shape {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (1 < p*q ∧ ¬(p*q).Prime) ∧ (p*q).primeFactorsList.length = 2 := by
  refine ⟨⟨one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le,Nat.not_prime_mul hp.ne_one hq.ne_one⟩,?_⟩
  rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq]
  rfl

def consecutive (i : ℕ) :=
  Nat.nth Nat.Prime (2*i) * Nat.nth Nat.Prime (2*i+1)

theorem nth_pr (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem nth_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem consecutive_mono : StrictMono consecutive :=
  fun _ _ hi => Nat.mul_lt_mul_of_lt_of_lt (nth_mono (by omega)) (nth_mono (by omega))

theorem consecutive_support : Sparse (flag (Set.range consecutive)) 2 1 := by
  have mem (m) (hm : flag (Set.range consecutive) m ≠ 0) : m ∈ Set.range consecutive :=
    by rwa [← flag_support (Set.range consecutive)]
  refine ⟨?_,?_,flag_small _,fun p hp => ?_⟩
  · intro m hm
    obtain ⟨i,rfl⟩ := mem m hm
    exact (pair_shape (nth_pr _) (nth_pr _)).1
  · intro m hm
    obtain ⟨i,rfl⟩ := mem m hm
    exact (pair_shape (nth_pr _) (nth_pr _)).2.le
  apply ((Set.finite_Iic p).image consecutive).subset
  intro m hm
  obtain ⟨i,rfl⟩ := mem m hm.2
  refine ⟨i,?_,rfl⟩
  change i ≤ p
  rcases hp.dvd_mul.mp hm.1 with h|h
  · exact le_trans (by omega : i ≤ 2*i)
      ((nth_mono.id_le _).trans ((Nat.prime_dvd_prime_iff_eq hp (nth_pr _)).mp h).ge)
  · exact le_trans (by omega : i ≤ 2*i+1)
      ((nth_mono.id_le _).trans ((Nat.prime_dvd_prime_iff_eq hp (nth_pr _)).mp h).ge)

theorem consecutive_adjoin (hb : 2 ≤ b) (hc : Rich χ) :
    LinearIndependent ℚ (fun o : Option (List α) =>
      o.casesOn' (∑' i : ℕ, 1/((b:ℝ)^consecutive i-1)) (family χ b)) := by
  let A := Set.range consecutive
  have hi : (Function.support (flag A)).Infinite := by
    rw [flag_support]
    exact Set.infinite_range_of_injective consecutive_mono.injective
  have he : (∑' i : ℕ, 1/((b:ℝ)^consecutive i-1)) = lambert b (flag A) := by
    have h : Function.support (fun m => (flag A m:ℝ)/((b:ℝ)^m-1)) ⊆ Set.range consecutive := by
      intro m hm
      by_contra hn
      exact hm (by simp [flag,show m ∉ A from hn])
    rw [lambert,← consecutive_mono.injective.tsum_eq h]
    apply tsum_congr
    intro i
    simp [flag,show consecutive i ∈ A from ⟨i,rfl⟩]
  rw [he]
  exact adjoin hb hc consecutive_support hi

end PrimeWords
