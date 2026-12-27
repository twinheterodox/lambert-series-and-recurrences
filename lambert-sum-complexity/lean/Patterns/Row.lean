module
public import Patterns.Draw

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Grid
open Finset Real Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j n : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

structure Delay (g : Grid A P K H R t₀ t β) : Prop where
  late : K+1 + 16*factorCost P.s g.N t₀ t ≤ H
  deep : 2*(K+1) ≤ depth (log P.X)

def charge (R j n : ℕ) := (3*((R:ℝ)+2)*j)^2 * exp ((n:ℝ)/16)

theorem charge_le (hj : j = K+1+n) :
    (CRT.linear R (K+1) j:ℝ)^2 * exp ((n:ℝ)/16) ≤ charge R j n := by
  have h : (K:ℝ)+1+j+1 ≤ 3*j := by exact_mod_cast (by omega : K+1+j+1 ≤ 3*j)
  unfold charge CRT.linear
  push_cast
  rw [mul_comm 3 ((R:ℝ)+2), mul_assoc _ 3]
  gcongr

theorem charge_one (R n : ℕ) (hj : 1 ≤ j) : 1 ≤ charge R j n := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by nlinarith))
    (one_le_exp (by positivity))

namespace Draw
variable (d : Draw g c)
theorem gcd_charge (h : Delay g) (i : g.I) (hj : j = K+1+n) (hl : H < j) :
    tau (Nat.gcd (d.a i j) g.W) ≤ charge R j n := by
  rw [← d.gcd_y i j 0]
  apply (g.gcd_tau (d.residue i j 0)).trans
  apply le_trans _ (charge_le hj)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← exp_log (by positivity : (0:ℝ)<2^factorCost P.s g.N t₀ t),log_pow]
  apply exp_le_exp.mpr
  have h1 : (16:ℝ)*factorCost P.s g.N t₀ t ≤ n := by
    exact_mod_cast (by have := h.late; omega : 16*factorCost P.s g.N t₀ t ≤ n)
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Nat.cast_nonneg (α:=ℝ) (factorCost P.s g.N t₀ t)]

theorem point (h : Delay g) (i : g.I) (hj : j = K+1+n)
    (ho : i ≠ c ∨ j ≠ K+1) (z : ℕ) :
    (F A (d.m i z+j):ℝ) ≤ charge R j n * tau (quotient (d.a i j) g.W z) := by
  refine (F_bound A _).2.trans ?_
  by_cases hl : j ≤ H
  · rw [d.signal (by omega) hl,g.ins_off c i ho,one_mul]
    apply (tau_mul _ _).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold tau; positivity)
    refine (tau_le_self _).trans ((Nat.cast_le.mpr (g.tab.init.growth j)).trans ?_)
    rw [Nat.cast_pow]
    exact (le_mul_of_one_le_right (by positivity)
      (one_le_exp (by positivity))).trans (charge_le hj)
  · have hy : d.m i z+j ∣ d.y i j z := by rw [y,d.identity]; exact dvd_mul_left _ _
    have hp : d.y i j z ≠ 0 := by rw [y,d.identity]; exact (Nat.mul_pos (g.dpos i) (by omega)).ne'
    have ht : tau (d.m i z+j) ≤ tau (d.y i j z) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      exact fun a ha => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans hy,hp⟩
    refine ht.trans ?_
    rw [y,val_factor]
    exact (tau_mul _ _).trans (mul_le_mul_of_nonneg_right (d.gcd_charge h i hj (by omega))
      (by unfold tau; positivity))
end Draw
end
end E257.Grid
namespace E257.Grid
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j n N : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

theorem mb_lo (hn : 0 < N) (hj : 1 ≤ j) : 132*(j:ℝ)^2 ≤ meanBound N j := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hJ : (1:ℝ) ≤ j := by exact_mod_cast hj
  apply mul_le_mul _ (pow_le_pow_right₀ hJ (by decide : 2 ≤ 10)) (by positivity) (by positivity)
  linarith [one_le_pow₀ (n:=4) hN]

theorem deep_aux (h : Delay g) (hx : 1 < log P.X)
    (hj : j = K+1+n) (hd : depth (log P.X) < j) :
    log P.X ^ 2 ≤ exp ((n:ℝ)/16) := by
  have he : (j:ℝ) ≤ 2*n := by exact_mod_cast (by have := h.deep; omega : j ≤ 2*n)
  have hh : 100*log (log P.X) ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd.le)
  rw [← exp_log (by positivity : 0 < log P.X ^ 2),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) n]

namespace Draw
variable (d : Draw g c)

theorem quot_mean (h : Delay g) (hx : Safe g) (i : g.I) (hj : j = K+1+n)
    (hs : (j:ℝ) ≤ √P.X) :
    ∑ z ∈ d.S, tau (quotient (d.a i j) g.W z) ≤
    meanBound g.M j * charge R j n ^ 2 * exp ((n:ℝ)/16) * d.S.card := by
  have hjp : 1 ≤ j := by omega
  have h1 := one_le_pow₀ (n:=2) (charge_one R n hjp)
  have h2 := one_le_exp (by positivity : 0 ≤ (n:ℝ)/16)
  have h3 : 0 ≤ meanBound g.M j := by unfold meanBound; positivity
  have hb := d.bounded i j hjp hs
  by_cases hd : j ≤ depth (log P.X)
  · apply le_trans (b:=meanBound g.M j * charge R j n ^ 2 * d.S.card) _ <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h2) (by positivity)
    exact (d.col.short hx.level g.mpos i hjp hd hb).trans <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h3 h1) (by positivity)
  · have hm : 132 ≤ meanBound g.M j := by
      refine le_trans ?_ (mb_lo g.mpos hjp)
      have h4 : (1:ℝ) ≤ j := by exact_mod_cast hjp
      linarith [one_le_pow₀ (n:=2) h4]
    exact (unrestricted_mean hx.level.le g.modpos d.col.classes hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hm.trans (le_mul_of_one_le_right h3 h1))
        (deep_aux h hx.level hj (by omega)) (by positivity) (by positivity)) (by positivity))

def price (R N K : ℕ) := 40000000000000*(3*((R:ℝ)+2))^6*N^4*((K:ℝ)+2)^16
def coeff (n : ℕ) := ((n:ℝ)+1)^16 * exp ((n:ℝ)/4)

theorem combine (R N : ℕ) (hj : j = K+1+n) :
    charge R j n * (meanBound N j * charge R j n ^ 2 * exp ((n:ℝ)/16)) ≤
      price R N K * coeff n := by
  have h1 : (j:ℝ) ≤ ((K:ℝ)+2)*(n+1) := by
    rw [hj]; push_cast; nlinarith [show 0 ≤ (K:ℝ)*n by positivity]
  have he : exp ((n:ℝ)/4) = exp ((n:ℝ)/16)^4 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  unfold price coeff charge meanBound
  rw [he]
  have hr : 0 ≤ (R:ℝ)+2 := by positivity
  generalize ((R:ℝ)+2) = q at *
  generalize ((K:ℝ)+2) = a at *
  generalize ((n:ℝ)+1) = b at *
  calc
    _ = 40000000000000*(3*q)^6*N^4*(j:ℝ)^16*exp ((n:ℝ)/16)^4 := by ring
    _ ≤ 40000000000000*(3*q)^6*N^4*(a*b)^16*exp ((n:ℝ)/16)^4 := by gcongr
    _ = _ := by ring

theorem all_mean (h : Delay g) (hx : Safe g) (i : g.I) (hj : j = K+1+n)
    (ho : i ≠ c ∨ j ≠ K+1) :
    ∑ z ∈ d.S, (F A (d.m i z+j):ℝ) ≤ price R g.M K * coeff n * d.S.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (combine R g.M hj) (by positivity))
  have hjp : 1 ≤ j := by omega
  have hc := charge_one R n hjp
  by_cases hs : (j:ℝ) ≤ √P.X
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.quot_mean h hx i hj hs) (by linarith))
    rw [mul_sum]
    exact sum_le_sum fun z _ => d.point h i hj ho z
  · rw [mul_comm _ (d.S.card:ℝ),← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => ((F_bound A _).2.trans (tau_le_self _)).trans ?_
    have hJ : (1:ℝ) ≤ j := by exact_mod_cast hjp
    have hX : P.X ≤ (j:ℝ)^2 := (sqrt_le_iff.mp (le_of_not_ge hs)).2
    have hm := mb_lo g.mpos hjp
    have h0 : 0 ≤ meanBound g.M j := by unfold meanBound; positivity
    rw [Nat.cast_add]
    refine le_trans (b:=meanBound g.M j) ?_ (le_mul_of_one_le_left (by positivity) hc |>.trans' ?_)
    · nlinarith [d.small i z hz]
    · exact (le_mul_of_one_le_right h0 (one_le_pow₀ (n:=2) hc)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))
end Draw
end
end E257.Grid
namespace E257.Grid.Draw
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}
def tailWeight (b n : ℕ) := coeff (n+1) * (1/(b:ℝ))^(n+1)
def mass (b : ℕ) := ∑' n : ℕ, tailWeight b n

set_option maxHeartbeats 1000000 in
theorem summable_tailWeight (hb : 2 ≤ b) : Summable (tailWeight b) := by
  let r := exp (1/4) * (1/(b:ℝ))
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hr : 0 < r := by unfold r; positivity
  have hh : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    unfold r
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
    exact (exp_lt_exp.mpr (by norm_num : (1:ℝ)/4 < 1/2)).trans_le (exp_half_le_two.trans h1)
  have ht := (summable_nat_add_iff 2).mpr (summable_pow_mul_geometric_of_norm_lt_one 16 hh)
  refine (ht.mul_right r⁻¹).congr ?_
  intro n
  change ((↑(n+2:ℕ):ℝ)^16*r^(n+2))*r⁻¹ = _
  rw [mul_assoc,pow_succ r (n+1),mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  unfold tailWeight coeff r
  rw [mul_pow,← exp_nat_mul,← mul_assoc,show (↑(n+1:ℕ):ℝ)*(1/4) = (↑(n+1:ℕ):ℝ)/4 by ring]
  rw [show (↑(n+2:ℕ):ℝ) = (↑(n+1:ℕ):ℝ)+1 by push_cast; ring]

theorem mass_pos (b : ℕ) : 0 ≤ mass b :=
  tsum_nonneg fun _ => by unfold tailWeight coeff; positivity

variable (d : Draw g c)
theorem tail_mean (h : Delay g) (hx : Safe g) (hb : 2 ≤ b) (i : g.I) :
    ∑ z ∈ d.S, T A b (d.m i z+K+1) ≤ price R g.M K * mass b * d.S.card := by
  have h₁ := hasSum_sum (f:=fun z n =>
      (F A (d.m i z+K+1+n+1):ℝ) * (1/(b:ℝ))^(n+1))
    (a:=fun z => T A b (d.m i z+K+1)) (s:=d.S) (fun _ _ => tail_series A hb _)
  have h₂ := (((summable_tailWeight hb).hasSum).mul_left (price R g.M K)).mul_right (d.S.card:ℝ)
  unfold mass
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  refine h₁.summable.tsum_le_tsum (fun n => ?_) h₂.summable
  have he (z : ℕ) : d.m i z+K+1+n+1 = d.m i z+(K+1+(n+1)) := by omega
  simp only [he,← sum_mul,tailWeight]
  refine le_trans (mul_le_mul_of_nonneg_right (d.all_mean h hx i (n:=n+1) rfl
    (Or.inr (by omega))) (by positivity : 0 ≤ (1/(b:ℝ))^(n+1))) ?_
  exact le_of_eq (by ac_rfl)

theorem off_mean (h : Delay g) (hx : Safe g) (i : g.I) (hi : i ≠ c) :
    ∑ z ∈ d.S, (F A (d.m i z+K+1):ℝ) ≤ price R g.M K * d.S.card := by
  have hh := d.all_mean h hx i (n:=0) rfl (Or.inl hi)
  simpa [add_assoc,coeff] using hh

end
end E257.Grid.Draw
