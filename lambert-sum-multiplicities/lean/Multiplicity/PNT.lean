module
public import Multiplicity.Distribution
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section
namespace Multiplicity.Primes
open Finset Real Filter
open scoped Topology
noncomputable section

def countTo (x : ℕ) := ((Ioc 0 x).filter Nat.Prime).card

theorem growth : Tendsto (fun n : ℕ => (countTo n:ℝ)*log n/n) atTop (𝓝 1) := by
  simpa [Function.comp_def,countTo,Nat.ModEq,Nat.mod_one] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (Nat.coprime_one_left 1)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem counts {n : ℕ} (hn : 2 ≤ n) : countTo (2*n) ≤ countTo n + (primes n).card := by
  refine le_trans (card_le_card ?_) (card_union_le ((Ioc 0 n).filter Nat.Prime) (primes n))
  intro p hp
  obtain ⟨hx,hpr⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
  rcases le_or_gt p n with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h⟩,hpr⟩)
  have hne : p ≠ 2*n := by
    rintro rfl
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp (dvd_mul_right 2 n)
    omega
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h,h₂.lt_of_ne hne⟩,hpr⟩)

theorem dyadic : DyadicPNT := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  filter_upwards [growth.eventually_lt_const (by norm_num : (1:ℝ) < 11/10),
    hd.eventually (growth.eventually_const_lt (by norm_num : (9:ℝ)/10 < 1)),
    eventually_ge_atTop 2,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10*log 2))] with n hu hl hn hg
  have hpos : 0 < (n:ℝ) := by positivity
  have hc : (countTo (2*n):ℝ) ≤ countTo n + (primes n).card := by exact_mod_cast counts hn
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  change 10*log 2 ≤ log n at hg
  rw [div_lt_iff₀ hpos] at hu
  rw [lt_div_iff₀ (by positivity)] at hl
  push_cast at hl
  rw [log_mul (by norm_num) hpos.ne'] at hl
  linarith [mul_le_mul_of_nonneg_right hc hlog,
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) (countTo (2*n)))]

end
end Multiplicity.Primes
