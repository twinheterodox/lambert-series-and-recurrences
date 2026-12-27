module
public import Patterns.Expansion
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

noncomputable section
namespace Patterns
open Finset
open scoped Classical

def flag (A : Set ℕ) (n : ℕ) : ℤ := if n ∈ A then 1 else 0

theorem flag_le (A : Set ℕ) (n : ℕ) : |flag A n| ≤ (↑(1:ℕ):ℤ) := by
  unfold flag
  split <;> norm_num

def withOne {ι : Type*} (E : ι → Set ℕ) (b : ℕ) : Option ι → ℝ
  | none => 1
  | some i => value b (flag (E i))

variable {ι : Type*} {b : ℕ}

/-- The part of the signed conclusion needed for the independence argument. -/
def UnboundedLayers (b : ℕ) : Prop :=
  ∀ (f : ℕ → ℤ) (C : ℕ), (∀ n, |f n| ≤ C) → (Function.support f).Infinite →
    (∃ q : ℚ, value b f = q) → ∀ r : ℕ, ∃ n, f n ≠ 0 ∧ r < n.primeFactors.card

theorem flag_combination (hb : 2 ≤ b) (E : ι → Set ℕ) (I : Finset ι) (c : ι → ℤ) :
    value b (fun n => ∑ i ∈ I, c i * flag (E i) n) =
      ∑ i ∈ I, (c i : ℝ) * value b (flag (E i)) := by
  let F (i : ι) (n : ℕ) := (c i : ℝ) * ((flag (E i) n : ℝ) / ((b:ℝ)^n-1))
  have hs (i : ι) (_ : i ∈ I) : Summable (F i) :=
    (expansion hb (flag_le (E i))).1.mul_left _
  refine Eq.trans ?_ ((Summable.tsum_finsetSum hs).trans ?_)
  · refine tsum_congr fun n => ?_
    rw [Int.cast_sum,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun i _ => by simp only [F,Int.cast_mul,div_eq_mul_inv,mul_assoc]
  · exact sum_congr rfl fun i _ => tsum_mul_left

theorem independent_of_unbounded (hb : 2 ≤ b) (hu : UnboundedLayers b)
    (E : ι → Set ℕ) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (hi : ∀ i, (E i).Infinite)
    (hl : ∀ i, ∃ r : ℕ, ∀ n ∈ E i, n.primeFactors.card ≤ r) :
    LinearIndependent ℚ (withOne E b) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ,linearIndependent_iff']
  intro I c h
  choose r hr using hl
  let A : Option ι → Set ℕ := fun i => i.elim ∅ E
  let f := fun n => ∑ i ∈ I, c i * flag (A i) n
  have eqn : ∃ q : ℚ, value b f = q := by
    have he (i : Option ι) : c i • withOne E b i =
        (c i : ℝ)*value b (flag (A i)) + if i = none then (c i:ℝ) else 0 := by
      cases i with
      | none => simp [A,withOne,flag,value,zsmul_eq_mul]
      | some j => simp [A,withOne,zsmul_eq_mul]
    simp_rw [he] at h
    rw [sum_add_distrib,sum_ite_eq'] at h
    refine ⟨-((if none ∈ I then c none else 0:ℤ):ℚ),?_⟩
    rw [flag_combination hb A I c]
    push_cast
    split_ifs at h ⊢ <;> push_cast <;> linarith
  have hs : (Function.support f).Finite := by
    by_contra hf
    let C := ∑ i ∈ I, (c i).natAbs
    have hc (n) : |f n| ≤ (C:ℤ) := by
      unfold f C
      rw [Nat.cast_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul,Int.natCast_natAbs]
      exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using flag_le (A i) n)
    obtain ⟨n,hn,hn'⟩ := hu f C hc hf eqn (I.sup (fun i => i.elim 0 r))
    apply hn
    apply sum_eq_zero
    intro i hi'
    have hle := le_sup (f:=fun i : Option ι => i.elim 0 r) hi'
    cases i with
    | none => simp [A,flag]
    | some j =>
      have hout : n ∉ E j := fun he => hn'.not_ge ((hr _ _ he).trans hle)
      simp [A,flag,hout]
  have hz (j : ι) (hj : some j ∈ I) : c (some j) = 0 := by
    by_contra hne
    apply hi j
    apply hs.subset
    intro n hn
    change f n ≠ 0
    unfold f
    rw [sum_eq_single_of_mem (some j) hj]
    · simpa [A,flag,hn] using hne
    intro i _ hi'
    cases i with
    | none => simp [A,flag]
    | some l =>
      have hln : n ∉ E l :=
        Set.disjoint_left.mp (hd (show j ≠ l from fun h => hi' (congrArg some h.symm))) hn
      simp [A,flag,hln]
  rintro (_|j) hj
  · rw [sum_eq_single_of_mem none hj] at h
    · simpa [withOne,zsmul_eq_mul] using h
    rintro (_|j) hi' hn
    · exact (hn rfl).elim
    rw [hz _ hi',zero_smul]
  · exact hz _ hj

def layer (r : ℕ) : Set ℕ := {n | n.primeFactors.card = r+1}

theorem many_factors (r M : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n.primeFactors.card = r ∧ (0 < r → M < n) := by
  induction r with
  | zero => exact ⟨1,by simp⟩
  | succ r ih =>
    obtain ⟨n,hn,hc,_⟩ := ih
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (M+n+1)
    have hpn : p ∉ n.primeFactors := fun he =>
      (show n < p by omega).not_ge (Nat.le_of_dvd hn (Nat.mem_primeFactors.mp he).2.1)
    refine ⟨p*n,Nat.mul_pos pr.pos hn,?_,fun _ =>
      (show M < p by omega).trans_le (Nat.le_mul_of_pos_right _ hn)⟩
    rw [Nat.primeFactors_mul pr.ne_zero hn.ne',pr.primeFactors,singleton_union,
      card_insert_of_notMem hpn,hc]

theorem layers_of_unbounded (hb : 2 ≤ b) (hu : UnboundedLayers b) :
    LinearIndependent ℚ (withOne layer b) := by
  apply independent_of_unbounded hb hu
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro n (hi : n.primeFactors.card = i+1) (hj : n.primeFactors.card = j+1)
    omega
  · intro i hf
    obtain ⟨M,hM⟩ := hf.bddAbove
    obtain ⟨n,_,hn,h⟩ := many_factors (i+1) M
    exact (h (by omega)).not_ge (hM (show n ∈ layer i from hn))
  · exact fun i => ⟨i+1,fun _ hn => le_of_eq hn⟩

end Patterns
