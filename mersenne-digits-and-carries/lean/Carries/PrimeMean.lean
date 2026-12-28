module
public import Carries.Average
public import Carries.Block

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {d X : ℕ} {g : Finset ℕ}

def test (d m : ℕ) : ℝ := if d ∣ m + 1 then 1 else 0

theorem test_mean (d X : ℕ) : mean X (test d) = (↑(X / d : ℕ) : ℝ) / X := by
  simp [mean, test, Nat.card_multiples]

theorem test_le (hd : 0 < d) (X : ℕ) : mean X (test d) ≤ 1/d := by
  rw [test_mean]
  by_cases h : X = 0
  · subst X; simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_le_self X d

theorem test_exact (hx : 0 < X) (h : d ∣ X) : mean X (test d) = 1/d := by
  rw [test_mean]
  have hd := Nat.pos_of_dvd_of_pos h hx
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.div_mul_cancel h

namespace Pool

def mass (g : Finset ℕ) := ∑ p ∈ g, (1:ℝ)/p

def span (g : Finset ℕ) := ∏ p ∈ g, p

def primeSet (g : Finset ℕ) := ∀ p ∈ g, Nat.Prime p

theorem primeSet.mono (h : primeSet g) {s : Finset ℕ} (hs : s ⊆ g) : primeSet s :=
  fun p hp => h p (hs hp)

theorem span_pos (h : primeSet g) : 0 < span g := prod_pos (fun p hp => (h p hp).pos)

theorem span_dvd {s : Finset ℕ} (hs : s ⊆ g) : span s ∣ span g :=
  prod_dvd_prod_of_subset _ _ _ hs

theorem product_test (h : primeSet g) (m : ℕ) :
    ∏ p ∈ g, test p m = test (span g) m := by
  by_cases ha : ∀ p ∈ g, p ∣ m+1
  · rw [prod_eq_one (f := fun p => test p m) (fun p hp => ite_eq_left (ha _ hp))]
    exact (ite_eq_left (prod_primes_dvd (m+1) (fun p hp => (h p hp).prime) ha)).symm
  push Not at ha
  obtain ⟨p,hp,hn⟩ := ha
  rw [prod_eq_zero (f := fun p => test p m) hp (ite_eq_right hn)]
  exact (ite_eq_right (show ¬span g ∣ m+1 from
    fun h' => hn (dvd_trans (dvd_prod_of_mem id hp) h'))).symm

theorem factor_mean (h : primeSet g) (hx : 0 < X) (hd : span g ∣ X) (r : ℕ → ℝ) :
    mean X (fun m => ∏ p ∈ g, (r p * test p m + 1)) =
      ∏ p ∈ g, (r p * ((1:ℝ) / p) + 1) := by
  simp only [prod_add_one]
  rw [mean_sum g.powerset X (fun s m => ∏ p ∈ s, (r p * test p m))]
  refine sum_congr rfl (fun s hs => ?_)
  have ht := mem_powerset.mp hs
  simp only [prod_mul_distrib, product_test (h.mono ht)]
  rw [mean_scale,test_exact hx (dvd_trans (span_dvd ht) hd)]
  simp [span]

end Pool

end Carries
