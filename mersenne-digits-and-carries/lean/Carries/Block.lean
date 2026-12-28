module
public import Carries.Coefficient
public import Mathlib.Data.Nat.Squarefree

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

def atPos (s : Finset ℕ) (n : ℕ) := ∑ d ∈ s, if d ∣ n then (1:ℝ) else 0

theorem count_eq {n : ℕ} (h : n ≠ 0) (s : Finset ℕ) : (count ↑s n:ℝ) = atPos s n := by
  rw [atPos, ← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,count]
  congr 2
  ext d; simp [Nat.mem_divisors,h,and_comm]

namespace Pool.Groups
variable {K P : ℕ} (a : Groups K)
def Primes : Prop := ∀ p ∈ a.pool, Nat.Prime p

def expt (P : ℕ) (s : Finset ℕ) := P * ∏ p ∈ s, p

def subsets := a.pool.powerset.filter a.choose

def block (P : ℕ) := a.subsets.image (expt P)

def hits (v : ℕ) := a.pool.filter (· ∣ v)

theorem expt_inj (hp : a.Primes) (hP : 0 < P) :
    Set.InjOn (expt P) (↑a.subsets) := by
  intro s hs t ht he
  have eq := Nat.eq_of_mul_eq_mul_left hP he
  have h1 := Nat.primeFactors_prod (s := s) (fun p h => hp p
    (mem_powerset.mp (mem_filter.mp hs).1 h))
  have h2 := Nat.primeFactors_prod (s := t) (fun p h => hp p
    (mem_powerset.mp (mem_filter.mp ht).1 h))
  exact h1.symm.trans ((congrArg Nat.primeFactors eq).trans h2)

theorem support (hp : a.Primes) {d : ℕ} (hd : d ∈ a.block P) :
    P ∣ d ∧ P ≤ d ∧ ∃ p ∈ a.pool, P*p ∣ d := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  obtain ⟨ht,hc⟩ := mem_filter.mp hs
  have hx := mem_powerset.mp ht
  have hn : s ≠ ∅ := by intro h; subst s; exact a.no_empty hc
  obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hn
  exact ⟨dvd_mul_right _ _, Nat.le_mul_of_pos_right P (prod_pos (fun q h =>
    (hp _ (hx h)).pos)),p,hx hp', mul_dvd_mul_left P (dvd_prod_of_mem id hp')⟩

theorem single {p : ℕ} (h : p ∈ a.pool) (P) : P*p ∈ a.block P :=
  mem_image.mpr ⟨{p},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr h),
    a.singleton p⟩, by simp [expt]⟩

theorem restrict (hp : a.Primes) (hP : 0 < P) (v : ℕ) :
    {s ∈ a.subsets | expt P s ∣ P*v} = (a.hits v).powerset.filter a.choose := by
  ext s
  simp only [subsets,mem_filter,mem_powerset,hits,expt,mul_dvd_mul_iff_left hP.ne']
  constructor
  · rintro ⟨⟨h,hc⟩, hd⟩
    exact ⟨fun p h1 => mem_filter.mpr ⟨h h1, dvd_trans (dvd_prod_of_mem id h1) hd⟩,hc⟩
  rintro ⟨hs,hc⟩
  have ht := hs.trans (filter_subset _ _)
  exact ⟨⟨ht,hc⟩, prod_primes_dvd _ (fun p h => (hp _ (ht h)).prime)
    (fun p h => (mem_filter.mp (hs h)).2)⟩

theorem block_count (hp : a.Primes) (hP : 0 < P) (v : ℕ) :
    atPos (a.block P) (P*v) = base (a.hits v) + a.W (a.hits v) := by
  rw [atPos, block, sum_image (a.expt_inj hp hP), ← sum_filter, a.restrict hp hP,
    ← a.formula, sum_filter]
  refine sum_congr rfl (fun s _ => ?_)
  rw [choose]
  rcases a.choices s with h|h <;> simp [h]

end Pool.Groups

end Carries
