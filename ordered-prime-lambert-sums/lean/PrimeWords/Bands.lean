module

public import PrimeWords.Applications
public import Mathlib.NumberTheory.SumPrimeReciprocals

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


namespace Example
open Filter Topology

def band (m n : ℕ) := (Ioc m n).filter Nat.Prime

theorem available (m : ℕ) : ∃ n, 1 ≤ ∑ i ∈ band m n, 1/(i:ℝ) := by
  let f := {p : ℕ | p.Prime}.indicator fun i => (1:ℝ)/i
  have h : Tendsto (fun n => ∑ i ∈ range n, f i) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f:=f) (fun n => by by_cases hn : n.Prime <;> simp [f,hn])).mp
        not_summable_one_div_on_primes
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (m+1)).and
    (h.eventually (eventually_ge_atTop ((∑ i ∈ range (m+1), f i)+1)))).exists
  refine ⟨n-1,?_⟩
  have hset : range n = range (m+1) ∪ Ioc m (n-1) := by
    ext i; simp;omega
  have hd : Disjoint (range (m+1)) (Ioc m (n-1)) := by
    apply disjoint_left.mpr
    simp;omega
  have ht : ∑ i ∈ Ioc m (n-1), f i = ∑ i ∈ band m (n-1), 1/(i:ℝ) := by
    rw [band,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : Nat.Prime j <;> simp [f,hj]
  change _ ≤ ∑ i ∈ range n, f i at he
  rw [hset,sum_union hd,ht] at he
  exact le_of_add_le_add_left he

open scoped Classical

def stop (m : ℕ) : ℕ := sInf {n : ℕ | 1 ≤ ∑ i ∈ band m n, 1/(i:ℝ)}
def cut : ℕ → ℕ
  | 0 => 0
  | i+1 => stop (cut i)
def primes (i : ℕ) := band (cut i) (cut (i+1))

theorem mass (i : ℕ) : 1 ≤ ∑ p ∈ primes i, 1/(p:ℝ) :=
  Nat.sInf_mem (s:={n : ℕ | 1 ≤ ∑ p ∈ band (cut i) n, 1/(p:ℝ)}) (available (cut i))

theorem first (i n : ℕ) (h : n < cut (i+1)) :
    ∑ p ∈ band (cut i) n, 1/(p:ℝ) < 1 :=
  lt_of_not_ge fun he => h.not_ge (Nat.sInf_le (s:={n : ℕ | 1 ≤ ∑ p ∈ band (cut i) n, 1/(p:ℝ)}) he)

theorem member {i p : ℕ} (h : p ∈ primes i) : cut i < p ∧ p ≤ cut (i+1) ∧ p.Prime := by
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  exact ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2,hp⟩

theorem nonempty (i : ℕ) : (primes i).Nonempty := by
  by_contra h
  have := mass i
  norm_num [not_nonempty_iff_eq_empty.mp h] at this

theorem growing : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨p,hp⟩ := nonempty i
  exact (member hp).1.trans_le (member hp).2.1

theorem index_lt {i p : ℕ} (h : p ∈ primes i) : i < p :=
  (growing.id_le i).trans_lt (member h).1

theorem earlier {i j : ℕ} (h : i < j) : Before (primes i) (primes j) :=
  fun _ hp _ hq => (member hp).2.1.trans_lt
    ((growing.monotone (Nat.succ_le_of_lt h)).trans_lt (member hq).1)

theorem unique {i j p : ℕ} (hp : p ∈ primes i) (hq : p ∈ primes j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (earlier h _ hp _ hq).false.elim
  · exact h
  · exact (earlier h _ hq _ hp).false.elim

def pairs (i : ℕ) := primes (2*i) ×ˢ primes (2*i+1)
def products (i : ℕ) := (pairs i).image (fun x => x.1*x.2)
def E := {n | ∃ i, n ∈ products i}

theorem product_iff {n i : ℕ} :
    n ∈ products i ↔ ∃ p ∈ primes (2*i), ∃ q ∈ primes (2*i+1), p*q=n := by
  simp [products,pairs]
  grind

theorem same {i j p q p' q' : ℕ} (hp : p ∈ primes (2*i)) (_hq : q ∈ primes (2*i+1))
    (hu : p' ∈ primes (2*j)) (hv : q' ∈ primes (2*j+1)) (he : p*q=p'*q') :
    i=j ∧ p=p' ∧ q=q' := by
  have pr := (member hp).2.2
  have hd : p ∣ p'*q' := he ▸ dvd_mul_right p q
  rcases pr.dvd_mul.mp hd with h|h
  · have h' := (Nat.prime_dvd_prime_iff_eq pr (member hu).2.2).mp h
    subst p'
    have := unique hp hu
    exact ⟨by omega,rfl,Nat.eq_of_mul_eq_mul_left pr.pos he⟩
  · have h' := (Nat.prime_dvd_prime_iff_eq pr (member hv).2.2).mp h
    subst q'
    have := unique hp hv
    omega

end Example

end PrimeWords
