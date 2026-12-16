module

public import PrimeWords.Density

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Example
open Filter Topology
open scoped Classical

def both (A B : Finset ℕ) (n : ℕ) :=
  free 1 ∅ n - free 1 A n - free 1 B n + free 1 (A ∪ B) n

theorem both_limit {A B : Finset ℕ} (hp : ∀ p ∈ A, p.Prime)
    (hq : ∀ q ∈ B, q.Prime) (hd : Disjoint A B) :
    Tendsto (mean (both A B)) atTop (𝓝 ((1-V A)*(1-V B))) := by
  have h (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
      Tendsto (mean (free 1 S)) atTop (𝓝 (V S)) := by
    simpa using free_density hs (d:=1) (by decide) (by simp)
  have hh := (((h ∅ (by simp)).sub (h A hp)).sub (h B hq)).add
    (h (A ∪ B) (fun p hm => (mem_union.mp hm).elim (hp p) (hq p)))
  have he : (1-V A)*(1-V B) = V ∅ - V A - V B + V (A ∪ B) := by
    unfold V
    rw [prod_union hd,prod_empty]
    ring
  rw [he]
  change Tendsto (fun X => mean (both A B) X) _ _
  simpa only [both,mean,sum_sub_distrib,sum_add_distrib,sub_div,add_div] using hh

def count (T n : ℕ) := #(n.divisors.filter fun m => T < m ∧ m ∈ E)

theorem both_le (T n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    both (primes (2*T)) (primes (2*T+1)) n ≤ (count T n:ℝ)^a := by
  let A := primes (2*T)
  let B := primes (2*T+1)
  have aux : both A B n ≤ (count T n:ℝ)^a := by
    have he (S : Finset ℕ) : free 1 S n = if (∀ p ∈ S, ¬p ∣ n) then 1 else 0 := by
      simp [free]
    have hu : (∀ p ∈ A ∪ B, ¬p ∣ n) ↔ (∀ p ∈ A, ¬p ∣ n) ∧ (∀ p ∈ B, ¬p ∣ n) := by
      simp [mem_union,or_imp,forall_and]
    have hz : 0 ≤ (count T n:ℝ)^a := by positivity
    unfold both
    simp only [he,hu]
    by_cases hA : ∀ p ∈ A, ¬p ∣ n
    · rw [ite_eq_left hA]
      by_cases hB : ∀ p ∈ B, ¬p ∣ n
      · rw [ite_eq_left hB,ite_eq_left (And.intro hA hB)]
        simpa using hz
      rw [ite_eq_right hB,ite_eq_right (not_and.mpr (fun _ => hB))]
      simpa using hz
    by_cases hB : ∀ p ∈ B, ¬p ∣ n
    · rw [ite_eq_right hA,ite_eq_left hB,ite_eq_right (not_and.mpr (fun h => (hA h).elim))]
      simpa using hz
    have hs : 1 ≤ count T n := by
      push Not at hA hB
      obtain ⟨p,hp,hpn⟩ := hA
      obtain ⟨q,hq,hqn⟩ := hB
      have hlt := earlier (by omega : 2*T < 2*T+1) p hp q hq
      have hc := (Nat.coprime_primes (member hp).2.2 (member hq).2.2).mpr hlt.ne
      have hm : p*q ∈ products T := product_iff.mpr ⟨p,hp,q,hq,rfl⟩
      exact card_pos.mpr ⟨p*q,mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hc.mul_dvd_of_dvd_of_dvd hpn hqn,hn.ne'⟩,later hm,⟨T,hm⟩⟩⟩
    simpa [hA,hB] using Real.one_le_rpow (by exact_mod_cast hs : 1 ≤ (count T n:ℝ)) ha.le
  exact aux

/-- Lower limit in its eventual lower-bound formulation, also valid if
the averages tend to infinity. -/
theorem fractional (T : ℕ) {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x < (1-Real.exp (-1))^2) :
    ∀ᶠ X : ℕ in atTop, x < (∑ n ∈ Icc 1 X, (count T n:ℝ)^a)/(X:ℝ) := by
  have he := earlier (by omega : 2*T < 2*T+1)
  have hd : Disjoint (primes (2*T)) (primes (2*T+1)) :=
    disjoint_left.mpr fun p hp hq => (he p hp p hq).false
  have ht := both_limit (fun _ hm => (member hm).2.2) (fun _ hm => (member hm).2.2) hd
  have hl : x < (1-V (primes (2*T)))*(1-V (primes (2*T+1))) := by
    rw [sq] at hx
    have h0 : 0 ≤ 1-Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    have h (i) : 1-Real.exp (-1) ≤ 1-V (primes i) := sub_le_sub_left (density_cost i) _
    exact hx.trans_le (mul_le_mul (h _) (h _) h0 (h0.trans (h _)))
  filter_upwards [(tendsto_order.mp ht).1 x hl] with X hX
  exact hX.trans_le (div_le_div_of_nonneg_right
    (sum_le_sum fun n hn => both_le T n (mem_Icc.mp hn).1 a ha) (by positivity))

end Example

end PrimeWords
