module

public import RareRepeats.LambertVariation.Avoid

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real Filter
open scoped Classical Topology

theorem poly_small (r : ℝ) (D : ℕ) {b : ℕ} (hb : 2 ≤ b) :
    ∀ᶠ M : ℕ in atTop, r*(M:ℝ)^D < (b:ℝ)^M := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt D hb').const_mul r
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with M hM
  change r*((M:ℝ)^D/(b:ℝ)^M) < 1 at hM
  rwa [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hM

def envelope (j : ℕ) := 96 * exp 2000 * ((j:ℝ)+1)^143

theorem envelope_inc {j k : ℕ} (h : j ≤ k) : envelope j ≤ envelope k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)

namespace Trial
variable (U : Trial) {n j : ℕ}

theorem bound (hn : n ∈ U.draw.pool) (he : ¬U.sched.Excess 0 n) (hj : 1 ≤ j) :
    ((U.m n+j).divisors.card:ℝ) ≤ envelope j := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  by_cases hl : j ≤ length U.t
  · let g := (wheels U.M+j).gcd (wheels U.M)
    have hg : g ∣ j := (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)
    have hh := U.sched.load hn he (i:=0) (by simp [sched]) (j:=j) (mem_Icc.mpr ⟨hj,hl⟩)
    have hu : (g.divisors.card:ℝ) ≤ (j:ℝ)+1 :=
      le_trans (by exact_mod_cast (Nat.card_divisors_le_self _).trans (Nat.le_of_dvd hj hg) :
        (g.divisors.card:ℝ) ≤ j) (by linarith)
    change ((n+wheels U.M+j).divisors.card:ℝ) ≤ _
    rw [add_assoc]
    simp only [sched,Schedule.cap,zero_add,Nat.cast_one,one_pow,mul_one] at hh
    refine hh.trans ?_
    unfold envelope
    rw [show 143=134+9 by rfl,pow_add _ 134 9,← mul_assoc, mul_assoc _ (_^8),
      ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
  · have hu := U.m_bound hn
    have h : ((U.m n+j).divisors.card:ℝ) ≤ 3*((j:ℝ)+1) := by
      exact_mod_cast (Nat.card_divisors_le_self _).trans
        (by omega : U.m n+j ≤ 3*(j+1))
    refine h.trans (mul_le_mul ?_ (le_self_pow₀ (by linarith) (by decide : 143 ≠ 0))
      (by positivity) (by positivity))
    linarith [one_le_exp_iff.mpr (by norm_num : (0:ℝ)≤2000)]

theorem at_tail (hn : n ∈ U.draw.pool) (he : ¬U.sched.Excess 0 n) (i : ℕ) :
    ((U.m n + U.M + (i+1)).divisors.card:ℝ) ≤
      (96 * exp 2000 * 3^143 * (U.M:ℝ)^143) * ((i:ℝ)+1)^143 := by
  rw [add_assoc]
  refine (U.bound hn he (j:=U.M+(i+1)) (by omega)).trans ?_
  have hm : (1:ℝ) ≤ U.M := by exact_mod_cast U.hm
  unfold envelope
  rw [mul_assoc _ _ (((i:ℝ)+1)^143),← mul_pow,mul_assoc _ (3^143),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

end Trial
end LambertVariation.Sieve
