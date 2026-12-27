module
public import Patterns.Force

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Finish
open Finset Real Filter Grid
open scoped Classical
noncomputable section
variable {b K H R t₀ t : ℕ} {a d e β γ E : ℝ}

def up (a : ℝ) (K : ℕ) := ⌈exp ((K:ℝ)^a)⌉₊

theorem ceil_power (ha : 0 < a) (hd : a < d) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ K : ℕ in atTop, (up a K:ℝ)^m ≤ exp ((K:ℝ)^d) := by
  filter_upwards [Box.sep_power hd (by positivity : 0 < (m:ℝ)*2),
    eventually_ge_atTop (1:ℕ)] with K h hk
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have h1 : 1 ≤ (K:ℝ)^a := one_le_rpow hK ha.le
  have h2 : (up a K:ℝ) ≤ exp (2*(K:ℝ)^a) := by
    have h3 : (up a K:ℝ) < exp ((K:ℝ)^a)+1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [two_mul,exp_add]
    nlinarith [add_one_le_exp ((K:ℝ)^a)]
  refine (pow_le_pow_left₀ (by positivity) h2 m).trans ?_
  rw [← exp_nat_mul,← mul_assoc]
  exact exp_le_exp.mpr h

theorem polynomial (ha : 0 < a) :
    ∀ᶠ K : ℕ in atTop, (K:ℝ)+2 ≤ exp ((K:ℝ)^a) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop ha).def (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop (2:ℕ)] with K h hk
  have hK : (2:ℝ) ≤ K := by exact_mod_cast hk
  rw [Real.norm_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ K)),
      Real.norm_of_nonneg (rpow_nonneg (by positivity : (0:ℝ) ≤ K) _)] at h
  refine le_trans (by nlinarith : (K:ℝ)+2 ≤ (K:ℝ)^2) ?_
  rw [← log_le_iff_le_exp (by positivity : 0 < (K:ℝ)^2),log_pow]
  push_cast; linarith

structure Rates (b K R t₀ t H : ℕ) (E U : ℝ) : Prop where
  big : 40000000000000 ≤ E
  mass : 1+Draw.mass b ≤ E
  k : (K:ℝ)+2 ≤ E
  r : (R:ℝ)+2 ≤ E
  base : (t₀:ℝ) ≤ E
  first : E^100 ≤ t
  second : t^20 ≤ H
  third : (H:ℝ)^32 ≤ U
  fourth : U^8 ≤ exp K
  ready : Box.Avail H

theorem rates (ha : 0 < a) (hd : a < d) (he : d < e) (hb : e < β) (hβ : β < 1)
    (b R t₀ : ℕ) :
    ∀ᶠ K : ℕ in atTop, Rates b K R t₀ (up d K) (up e K) (exp ((K:ℝ)^a)) (exp ((K:ℝ)^β)) := by
  have ht : Tendsto (fun K : ℕ => exp ((K:ℝ)^a)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have he0 := (ha.trans hd).trans he
  obtain ⟨m,hm⟩ := eventually_atTop.1 Box.available
  filter_upwards [polynomial ha,ht.eventually (eventually_ge_atTop 40000000000000),
    ht.eventually (eventually_ge_atTop (1+Draw.mass b)),
    ht.eventually (eventually_ge_atTop ((R:ℝ)+2)),ht.eventually (eventually_ge_atTop (t₀:ℝ)),
    ceil_power ha hd 100 (by decide),ceil_power (ha.trans hd) he 20 (by decide),
    ceil_power he0 hb 32 (by decide), Box.sep_power hβ (by norm_num : (0:ℝ)<8),
    (polynomial he0),eventually_ge_atTop m] with K hk hbig hw hr ht₀ h1 h2 h3 h4 h5 h6
  have h7 : exp ((K:ℝ)^e) ≤ up e K := Nat.le_ceil _
  refine ⟨hbig,hw,hk,hr,ht₀,?_,?_,h3,?_,hm _ ?_⟩
  · exact (pow_le_pow_left₀ (exp_pos _).le (show exp ((K:ℝ)^a) ≤ up a K from Nat.le_ceil _) _).trans
      (h1.trans (Nat.le_ceil _))
  · exact_mod_cast h2.trans h7
  · rw [← exp_nat_mul]; rw [rpow_one] at h4
    apply exp_le_exp.mpr; push_cast; exact h4
  · have h8 := h5.trans h7
    exact h6.trans (Nat.cast_le.mp (by linarith : (K:ℝ) ≤ up e K))

variable {U : ℝ} (r : Rates b K R t₀ t H E U)
namespace Rates
include r
theorem E1 : 1 < E := by linarith [r.big]
theorem Et : E ≤ t := (le_self_pow₀ r.E1.le (by decide : 100 ≠ 0)).trans r.first
theorem t1 : 1 < t := by exact_mod_cast r.E1.trans_le r.Et
theorem tH : t ≤ H := (Nat.le_self_pow (by decide : 20 ≠ 0) t).trans r.second
theorem HU : (H:ℝ) ≤ U := by
  have h : (1:ℝ) ≤ H := by exact_mod_cast (by have := r.t1; have := r.tH; omega : 1 ≤ H)
  exact (le_self_pow₀ h (by decide : 32 ≠ 0)).trans r.third
theorem tU : (t:ℝ) ≤ U := (Nat.cast_le.mpr r.tH).trans r.HU
theorem high : 40000000000000 ≤ U := (r.big.trans r.Et).trans r.tU
theorem ruler : 800000 ≤ t ∧ K+2 ≤ t ∧ R+2 ≤ t ∧ t₀ ≤ t := by
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith [r.big,r.Et] : (800000:ℝ) ≤ t)
  · exact_mod_cast r.k.trans r.Et
  · exact_mod_cast r.r.trans r.Et
  · exact_mod_cast r.base.trans r.Et
end Rates
end
end E257.Finish
namespace E257.Finish.Rates
open Finset Real Grid Box
open scoped Classical
noncomputable section
variable {b K H R t₀ t N s : ℕ} {E U : ℝ} (r : Rates b K R t₀ t H E U)
include r

theorem row_price (hn : (N:ℝ) ≤ E) :
    2*t₀*N*Draw.price R N K*(1+Draw.mass b) < √(t:ℝ) := by
  have h1 := r.E1
  have h2 := r.mass
  have h3 := r.k
  have h4 := r.r
  have h5 := r.big
  have h6 := Draw.mass_pos b
  have h7 : (2:ℝ) ≤ E := by linarith
  have h8 : (3:ℝ) ≤ E := by linarith
  have h0 := r.base
  have h9 : E^50 ≤ √(t:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact r.first
  calc
    _ ≤ E*E*E*(E*(E*E)^6*E^4*E^16)*E := by unfold Draw.price; gcongr
    _ = E^37 := by ring
    _ < E^50 := pow_lt_pow_right₀ h1 (by decide)
    _ ≤ _ := h9

theorem nH (hn : (N:ℝ) ≤ E) : N^10 ≤ H := by
  have h : N ≤ t := Nat.cast_le.mp (hn.trans r.Et)
  exact (Nat.pow_le_pow_left h 10).trans
    ((Nat.pow_le_pow_right (by have := r.t1; omega : 0 < t) (by decide : 10 ≤ 20)).trans r.second)

theorem numeric (hn : (N:ℝ) ≤ E) (hs : s ≤ K) :
    K+1 + 16 * factorCost s N t t ≤ H ∧
    initialCost R K + factorCost s N t t + 2*cutSize N K ≤ H ∧
    3*cutSize N K ≤ H ∧ 120*N*(K+1) ≤ H := by
  obtain ⟨ht,hK,hR,ht₀⟩ := r.ruler
  have ht1 : 1 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have hn1 := Under.one (Nat.cast_le.mp (hn.trans r.Et))
  have hk1 := Under.one (by omega : K+1 ≤ t)
  have hc : Under t 6 (cutSize N K) :=
    ((Under.one (by omega : 200000 ≤ t)).mul hn1).mul (hk1.pow 4)
  have hf : Under t 5 (factorCost s N t t) := by
    have h1 := ((Under.one ht).mul (Under.one (by omega : s ≤ t))).mul (hn1.pow 2)
    have h2 := (Under.one ht2).mul ((Under.one (le_refl t)).mul (Under.one (le_refl t)))
    exact h1.add (h2.mono ht1 (by decide)) ht2
  have hi : Under t 6 (initialCost R K) := by
    have h : K+1+(K+1)+1 ≤ t^2 := by nlinarith
    exact ((Under.one hR).mul (show Under t 2 _ from h)).pow 2
  have h1 := (Under.one (by omega : 16 ≤ t)).mul hf
  have h2 := hi.add (hf.mono ht1 (by decide)) ht2
  have h3 := (Under.one ht2).mul hc
  have h4 := (Under.one (by omega : 3 ≤ t)).mul hc
  have h5 := ((Under.one (by omega : 120 ≤ t)).mul hn1).mul hk1
  have bound {i x : ℕ} (hx : Under t i x) (h : i ≤ 20) : x ≤ H := (hx.mono ht1 h).trans r.second
  exact ⟨bound ((hk1.mono ht1 (by decide)).add h1 ht2) (by decide),
    bound (h2.add h3 ht2) (by decide),bound h4 (by decide),bound h5 (by decide)⟩

end
end E257.Finish.Rates
