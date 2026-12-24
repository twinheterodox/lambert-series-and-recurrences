module

public import RareRepeats.LambertVariation.Ban

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

theorem count_mul (m n : ℕ) :
    (m*n).divisors.card ≤ m.divisors.card * n.divisors.card := by
  have h : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun z => z.1*z.2) := by
    intro d hd
    obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h1
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul h2⟩,
      Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul h2⟩⟩,rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (card_product _ _).le)

theorem count_pos {g : ℕ} (hg : 0 < g) : 0 < g.divisors.card :=
  card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hg.ne'⟩

theorem exponential_cost {S : Finset ℕ} {t : ℝ} {k g : ℕ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (h : ∀ p ∈ S, Nat.Prime p ∧ log p ≤ 100000*t ∧
      (p ≤ 2*k ∨ p ∣ g ∨ t/(k:ℝ)^2 < log p)) :
    exp (4*harmonic S) ≤ exp 2000 * (k:ℝ)^132 * (g.divisors.card:ℝ)^8 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : 0 < t := by linarith
  have hh := allowed_cost (by omega : 1 ≤ 2*k) hg (by positivity : 0 < t/(k:ℝ)^2)
    ((div_le_self ht'.le (one_le_pow₀ hk')).trans (by linarith)) h
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 : log 100000 ≤ 17 := calc
    _ ≤ log ((2:ℝ)^17) := log_le_log (by norm_num) (by norm_num)
    _ ≤ 17 := by rw [log_pow]; norm_num; linarith
  have hg' := count_pos hg
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_mul (by positivity)
    (by positivity),log_mul (by positivity) (by positivity),log_exp,log_pow,log_pow]
  push_cast at hh ⊢
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity),log_pow] at hh
  norm_num at hh
  linarith

end LambertVariation.Sieve
