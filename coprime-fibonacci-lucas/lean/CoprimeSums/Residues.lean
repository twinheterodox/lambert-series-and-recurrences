module

public import CoprimeSums.Density

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace Sieve
open scoped Classical

def reduce (Q n : ℕ) := n / Nat.gcd n Q

def hit (Q a n : ℕ) : ℕ :=
  (if h : ∃ t, n ∣ a + Q*t then h.choose else 0) % reduce Q n

theorem hit_prop {Q a n t : ℕ} (hn : 0 < n) (hd : n ∣ a + Q*t) :
    t % reduce Q n = hit Q a n := by
  have h : ∃ t, n ∣ a + Q*t := ⟨t,hd⟩
  rw [hit, dite_eq_left h]
  exact Nat.ModEq.cancel_left_div_gcd hn (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h.choose_spec).symm))

theorem reduced_cop {n j : ℕ} (Q : ℕ) (hc : n.Coprime j) :
    (reduce Q n).Coprime (reduce Q j) :=
  Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hc)

theorem reduced_full {Q n : ℕ} (hc : n.Coprime Q) : reduce Q n = n := by
  rw [reduce, hc.gcd_eq_one, Nat.div_one]

def forbidden (H Q b n : ℕ) := (Icc 1 H).image fun j => hit Q (b+j) n

theorem forbidden_card (H Q b n : ℕ) : #(forbidden H Q b n) ≤ H :=
  card_image_le.trans (by simp)

theorem avoids {S : Finset ℕ} {H Q b R t i j : ℕ}
    (ht : t ∈ sample (reduce Q) (forbidden H Q b) S R 1 0) (hi : i ∈ S)
    (hp : 0 < i) (hj : j ∈ Icc 1 H) : ¬ i ∣ b + Q*t + j := by
  rw [add_right_comm]
  intro hd
  exact (mem_filter.mp ht).2.2 i hi (mem_image.mpr ⟨j,hj,(hit_prop hp hd).symm⟩)

theorem valid {S : Finset ℕ} {H Q : ℕ} (b : ℕ) (hH : 1 ≤ H)
    (hc : (S : Set ℕ).Pairwise Nat.Coprime) (hm : ∀ i ∈ S, 2*H ≤ reduce Q i) :
    Valid (reduce Q) (forbidden H Q b) S := by
  have h0 (i : ℕ) (hi : i ∈ S) : 0 < reduce Q i := by have := hm i hi; omega
  refine ⟨h0, ?_, ?_, fun _ hi _ hj hn => reduced_cop _ (hc hi hj hn)⟩
  · intro i hi r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact Nat.mod_lt _ (h0 i hi)
  intro i hi
  have h1 := h0 i hi
  rw [p, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left 2 (forbidden_card H Q b i)).trans (hm i hi)

theorem sum_hits {S : Finset ℕ} {H Q b Z A k : ℕ}
    (h : Budget (reduce Q) (forbidden H Q b) S Z A k) (hz : 0 < Z)
    (E : Finset ℕ) (hE : ∀ n ∈ E, 0 < n ∧ n ≤ Z ∧ n.Coprime Q)
    (hc : ((S ∪ E : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime) (a : ℕ) :
    let X := sample (reduce Q) (forbidden H Q b) S (Z^2) 1 0
    ∑ t ∈ X, (#(E.filter fun n => n ∣ a + Q*t) : ℝ) ≤
      (8 * (#X : ℝ)) * ∑ n ∈ E, (1 : ℝ)/n := by
  intro X
  simp_rw [← sum_boole]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hp,hs,hq⟩ := hE n hn
  have h1 := reduced_full hq
  have hu := h.ratio hz n (hit Q a n) (by rw [h1]; exact hp) (by rw [h1]; exact hs)
    fun j hj ne => reduced_cop _ (hc (mem_union_right _ hn) (mem_union_left _ hj) ne)
  rw [h1] at hu
  rw [sum_boole, ← mul_div_assoc, mul_one]
  refine le_trans ?_ hu
  unfold C
  gcongr
  intro t ht
  obtain ⟨hh,hd⟩ := mem_filter.mp ht
  obtain ⟨hr,_,hw⟩ := mem_filter.mp hh
  have hg := hit_prop hp hd
  rw [h1] at hg
  exact mem_filter.mpr ⟨hr, show t % n = hit Q a n % n by rw [← hg, Nat.mod_mod], hw⟩

end Sieve
end CoprimeSums
