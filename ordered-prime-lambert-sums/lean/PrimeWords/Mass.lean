module

public import PrimeWords.Strata

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


variable {s L h k : ℕ}

theorem small_scale (hl : s ≤ 2^L) (k : ℕ) : 2*s*k ≤ 2^(2^(L+k+1)) := by
  have hk : k < 2^k := Nat.lt_two_pow_self
  calc
    _ ≤ 2*2^L*2^k := by gcongr
    _ = 2^(L+k+1) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le

theorem big_scale (hl : s ≤ 2^L) (hs : 1 ≤ s) (k h : ℕ) :
    (2*(span s h)^2)^2 ≤ (Z (h-k))^(2^(L+2*k+16)) := by
  have hz : 2 ≤ span s h := (Z_two _).trans (span_ge _ _ hs)
  have e : (2*(span s h)^2)^2 ≤ (span s h)^6 := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right ((span s h)^2) hz) 2).trans ?_
    exact le_of_eq (by ring)
  refine e.trans ?_
  unfold span Z
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hh : 4^h ≤ 4^(h-k)*4^k := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 4^(h-k)*4^k*(4000*2^L)*6 := by rw [← mul_assoc (4^h)];gcongr
    _ = 4^(h-k)*(2^(L+2*k)*24000) := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := by rw [pow_add _ _ 16];gcongr;decide

def mass (L k : ℕ) := 8*L+12*k+69

theorem options_mass (W h k : ℕ) (hl : s ≤ 2^L) (hs : 1 ≤ s) :
    ∑ p ∈ options W (span s h) s h k, (1:ℝ)/p ≤ mass L k := by
  let J := options W (span s h) s h k
  let A := J.filter (fun p => 2 < p ∧ p ≤ 2*s*k)
  let D := J.filter (fun p => Z (h-k) < p)
  have cop : (J : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq he
    exact (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr he
  have hA := CoprimeSums.reciprocal_bands (L+k+1) 2 (by decide) A
    (fun _ hp _ hq ne => cop (mem_filter.mp hp).1 (mem_filter.mp hq).1 ne)
    (fun _ hp => ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.trans (small_scale hl k)⟩)
  have hD := CoprimeSums.reciprocal_bands (L+2*k+16) (Z (h-k)) (Z_two _) D
    (fun _ hp _ hq ne => cop (mem_filter.mp hp).1 (mem_filter.mp hq).1 ne)
    (fun _ hp => ⟨(mem_filter.mp hp).2,(mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.trans
      (big_scale hl hs k h)⟩)
  have sub : J ⊆ {2} ∪ A ∪ D := by
    intro p hp
    have he := mem_filter.mp hp
    rcases he.2.2.2 with hh|hh
    · apply mem_union_left
      rcases (mem_Icc.mp he.1).1.eq_or_lt with h|h
      · exact mem_union_left _ (mem_singleton.mpr h.symm)
      exact mem_union_right _ (mem_filter.mpr ⟨hp,h,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hh⟩)
  let f := fun p : ℕ => (1:ℝ)/p
  have join (C E : Finset ℕ) : ∑ p ∈ C ∪ E, f p ≤ ∑ p ∈ C, f p + ∑ p ∈ E, f p := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold f; positivity)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((join _ _).trans ((add_le_add_left (join _ _) _).trans ?_))
  rw [sum_singleton]
  unfold f mass
  push_cast at *
  linarith


end Screen

end PrimeWords
