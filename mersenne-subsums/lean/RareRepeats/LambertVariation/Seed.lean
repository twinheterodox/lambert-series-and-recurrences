module

public import RareRepeats.LambertVariation.Reading

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

def length (t : ℝ) : ℕ := ⌈exp (65536*t)⌉₊

theorem length_lb (t : ℝ) : exp (65536*t) ≤ length t := Nat.le_ceil _

theorem length_ub {t : ℝ} (ht : 1 ≤ t) :
    4*(length t:ℝ) ≤ exp (100000*t) := by
  have e := one_le_exp_iff.mpr (by linarith : 0 ≤ 65536*t)
  have h : (length t:ℝ) ≤ 2*exp (65536*t) := by
    unfold length
    linarith [Nat.ceil_lt_add_one (exp_pos (65536*t)).le]
  have h8 : 8 ≤ exp (34464*t) := by linarith [add_one_le_exp (34464*t)]
  rw [show 100000*t=34464*t+65536*t by ring,exp_add]
  nlinarith

def wheels (M : ℕ) : ℕ := (Nat.factorial (2*M))^2

theorem wh_pos (M : ℕ) : 0 < wheels M := pow_pos (Nat.factorial_pos _) _

structure Trial where
  M : ℕ
  t : ℝ
  hm : 1 ≤ M
  ht : 1 ≤ t
  hw : (wheels M:ℝ) ≤ exp t

namespace Trial

variable (U : Trial) {n j p : ℕ}

def sched : Schedule where
  t := U.t
  R := length U.t
  W := wheels U.M
  N := 1
  rows := {0}
  H := length U.t
  s := fun _ j => wheels U.M+j
  ht := U.ht
  hR := length_lb _
  hw := wh_pos _
  small := U.hw
  few := by simp
  pos := by decide

abbrev draw := U.sched.sample 0
abbrev m (n : ℕ) := n+wheels U.M
abbrev cofactor (n j : ℕ) := (U.m n+j)/j

theorem wheel_le : wheels U.M ≤ length U.t := by
  have ht := U.ht
  exact_mod_cast U.hw.trans ((exp_le_exp.mpr (by linarith)).trans (length_lb U.t))

theorem j_le : U.M ≤ length U.t :=
  le_trans (Nat.le_of_dvd (wh_pos _) ((Nat.dvd_factorial U.hm
    (by omega : U.M ≤ 2*U.M)).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))) U.wheel_le

theorem m_bound (hn : n ∈ U.draw.pool) : U.m n ≤ 2*length U.t := by
  have h : n < length U.t := (U.draw.mem.mp hn).1
  unfold m
  have := U.wheel_le
  omega

theorem m_pos (n : ℕ) : 0 < U.m n := by unfold m;have := wh_pos U.M;omega

theorem wheel_dvd (hn : n ∈ U.draw.pool) : wheels U.M ∣ U.m n :=
  dvd_add (Nat.modEq_zero_iff_dvd.mp (U.draw.mem.mp hn).2.1) (dvd_refl _)

theorem early (hj : j ∈ Icc 1 U.M) : j ∣ Nat.factorial (2*U.M) :=
  Nat.dvd_factorial (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2;omega)

theorem gcd_eq (hj : j ∈ Icc 1 U.M) : (0+U.sched.s 0 j).gcd U.sched.W = j := by
  have hd : j ∣ wheels U.M := (U.early hj).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  change (0+(wheels U.M+j)).gcd (wheels U.M) = _
  rw [zero_add,add_comm,Nat.gcd_add_self_left,Nat.gcd_eq_left hd]

theorem cofactor_prime (hn : n ∈ U.draw.pool) (hj : j ∈ Icc 1 U.M)
    (hp : Nat.Prime p) (hd : p ∣ U.cofactor n j) :
    U.t/(U.M:ℝ)^2 < log p := by
  have ha : j ∣ U.m n := (U.early hj).trans
    ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (U.wheel_dvd hn))
  have h1 : ¬p ∣ Nat.factorial (2*U.M) := by
    intro h
    have h2 : p*j ∣ wheels U.M := by rw [wheels,sq];exact Nat.mul_dvd_mul h (U.early hj)
    have h3 : p ∣ U.m n/j := (Nat.dvd_div_iff_mul_dvd ha).mpr (by rw [mul_comm];exact h2.trans (U.wheel_dvd hn))
    rw [cofactor,Nat.add_div_right _ (mem_Icc.mp hj).1] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_right h3).mp hd)
  have h2 : ¬ p ∣ U.sched.W := fun h => h1 (hp.dvd_of_dvd_pow h)
  have h3 : p ∣ n+U.sched.s 0 j := by
    change p ∣ n+(wheels U.M+j)
    rw [← add_assoc]
    exact hd.trans (Nat.div_dvd_of_dvd (dvd_add ha (dvd_refl _)))
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have h4 : j ∈ Icc 1 U.sched.H := mem_Icc.mpr ⟨hl,hu.trans U.j_le⟩
  rcases U.sched.restriction hn (i:=0) (by simp [sched]) h4 hp h3 h2 with h|h
  · change p ≤ 2*(1*j) at h
    exact (h1 (Nat.dvd_factorial hp.pos (by omega))).elim
  · have ht := U.ht
    have he : U.t/(j:ℝ)^2 < log p := by simpa [sched] using h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by linarith) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _)) he

end Trial
end LambertVariation.Sieve
