module
public import Patterns.Slices

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}
variable [Fintype ι]
variable {p : ι → Finset ℕ} {H : ℕ} {A : Set ℕ} {U V : Finset ℕ}

abbrev Block (a k : ℕ) := ↥a.divisors × Fin (k+1) × Fin (k+1)

def single (A : Set ℕ) (d : ℕ) (W : Finset ℕ) : ℂ :=
  if d*bulk W ∈ A then 1 else 0

lemma unfold_count (ha : 0 < a) (hz : a ≤ Z) (hr : primes Z U) (A : Set ℕ) (P : Finset ℕ) :
    (count A (a * bulk (U \ P)):ℂ) =
    ∑ d : ↥a.divisors, ∑ W ∈ U.powerset, keep P W * single A d.val W := by
  have h : Layer.avail (Z:ℝ) ∅ (U \ P) := Layer.avail.sub hr sdiff_subset
  have he : (count A (a * bulk (U \ P)):ℤ) =
      ∑ W ∈ (U \ P).powerset, Layer.coeff (wt A) a W :=
    (count_cast _ _).trans (h.expand ha (Nat.cast_le.mpr hz))
  rw [← Int.cast_natCast,he,Int.cast_sum]
  simp_rw [← avoid_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro W _
  rw [Layer.coeff,Int.cast_sum,← sum_attach]
  apply sum_congr rfl
  intro d _
  by_cases he : d.val*(∏ q ∈ W, q) ∈ A <;> simp [single,bulk,wt,he]

lemma readings (ha : 0 < a) (hz : a ≤ Z) (hr : primes Z (U ∪ V))
    (hu : U.card ≤ k) (hv : V.card ≤ k) (hv' : Disjoint U V)
    (A : Set ℕ) (P : Finset ℕ) :
    (count A (a * bulk ((U ∪ V) \ P)):ℂ) =
    ∑ j : Block a k, reading A j.1.val U V j.2.1 j.2.2 P := by
  rw [unfold_count ha hz hr,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← decompose hu hv,union_sum hv']
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  have hd := hv'.mono (mem_powerset.mp hS) (mem_powerset.mp hT)
  rw [single,entry,bulk,prod_union hd,mul_assoc]
  rfl

theorem weight_bound (ha : 0 < a) (hr : primes Z U) (hc : U.card+Ω a ≤ k)
    (A : Set ℕ) (P : Finset ℕ) : count A (a * bulk (U \ P)) ≤ 2^k := by
  have h : Layer.avail (Z:ℝ) ∅ (U \ P) := Layer.avail.sub hr sdiff_subset
  have h1 : Ω (a*bulk (U \ P)) ≤ k := by
    rw [bulk,Ω_mul ha h.prod_pos,omega_sf h.sqfree,h.factors,add_comm]
    exact (Nat.add_le_add_right (card_le_card sdiff_subset) _).trans hc
  refine le_trans (card_filter_le _ _) ?_
  have hh := (tau_pow (Nat.mul_pos ha h.prod_pos)).trans (pow_le_pow_right₀ (by norm_num) h1)
  unfold Sieve.tau at hh
  exact_mod_cast hh

end Rigidity

end Patterns
