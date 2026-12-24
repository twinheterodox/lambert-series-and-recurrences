module

public import RareRepeats.LambertVariation.Scale

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve.Row
open Finset Real Regime
open scoped Classical

variable {R : Regime} {f : ℕ → ℤ} {S : Source R f} {b d i j a n v B x : ℕ}
  {E : Finset ℕ} {P : Schedule} (Y : Row P i) (A : Sequence b f)

def rest (a n j : ℕ) := (n+P.s i j)/(Y.g a j)

theorem quotient {u : ℕ} (hn : n ∈ (P.sample a).pool)
    (hd : Y.label ∣ n+Y.start) (hg : Y.g a j = Y.label*u) :
    Y.m n+j = u * Y.rest a n j := by
  have h : Y.g a j ∣ n+P.s i j := by
    change ((P.sample a).a+P.s i j).gcd (P.sample a).W ∣ _
    rw [← (P.sample a).gcd_at hn _]
    exact Nat.gcd_dvd_left _ _
  apply Nat.eq_of_mul_eq_mul_right Y.pos
  rw [Y.identity hd,mul_comm (_*_ ) Y.label,← mul_assoc,← hg]
  exact (Nat.mul_div_cancel' h).symm

theorem reduced (hl : j ∈ Icc 1 P.H) (hc : P.smooth a i j)
    (hv : ¬P.failed a n) :
    ((Y.rest a n j).divisors.card:ℝ) ≤ Schedule.cap P.N j 1 :=
  le_of_not_gt fun h => hv ⟨i,Y.mem,j,hl,hc,h⟩

theorem readout (C : Supply S b d) (hs : Scale A S.a B d P.N)
    (hE : ∀ z, R.ready x C.k E z → ¬ S.stop b C.t d z)
    {bit : Prop} (h0 : S.reach b C.t d v)
    (hn : n ∈ (P.sample a).pool) (hd : Y.label ∣ n+Y.start)
    (hl : 8*d+1 ∈ Icc 1 P.H) (hc : P.smooth a i (8*d+1))
    (hgood : ¬P.failed a n)
    (hg : Y.g a (8*d+1) = Y.label * (S.a * (if bit then v else 1)))
    (hr : bit → R.ready x C.k E (v * Y.rest a n (8*d+1)))
    (ht : reading b f (Y.m n+(8*d+1)) ≤ (b:ℝ)^(2*d)) :
    A.pulse (Y.m n) (8*d) < (b:ℤ)^(8*d+1) ∧
      (bit ↔ (b:ℤ)^(4*d) ≤ A.pulse (Y.m n) (8*d)) := by
  let w := Y.rest a n (8*d+1)
  have hw : w.divisors.card ≤ 2^d := by
    exact_mod_cast (Y.reduced hl hc hgood).trans hs.space
  have he := Y.quotient hn hd hg
  refine A.detectable hs.digit hs.denom ?_ ?_ ht
  · intro h
    simp only [ite_eq_right h,mul_one] at he
    rw [he]
    refine (A.count_le _).trans ?_
    have h1 : ((S.a*w).divisors.card:ℝ) ≤ (S.a.divisors.card:ℝ)*2^d := by
      exact_mod_cast (count_mul _ _).trans (Nat.mul_le_mul_left _ hw)
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) A.C)).trans ?_
    rw [← mul_assoc,two_mul,pow_add]
    exact mul_le_mul hs.off (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast A.hb) _)
      (by positivity) (by positivity)
  · intro h
    rw [ite_eq_left h] at he
    refine ⟨h0.2.trans ?_,?_⟩
    · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => A.nonneg i)
      exact Nat.divisors_subset_of_dvd (by omega) ⟨w,he⟩
    · rw [he,mul_assoc]
      exact C.limit hE h0 hw (hr h)

end LambertVariation.Sieve.Row
