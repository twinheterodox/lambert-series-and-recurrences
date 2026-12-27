module
public import Patterns.Independence
public import Patterns.Tables
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/
noncomputable section
open Filter Topology Finset Real
namespace E257
def scale (γ β : ℝ) (k : ℕ) (X : ℝ) (B : Finset ℕ) : Scale :=
  ⟨⌊γ*√(log k)⌋₊, X, exp ((k:ℝ)^β), X ^ (1 / exp ((k:ℝ)^β)), B⟩

def OnScales (γ β : ℝ) (f : ℕ → Scale → Prop) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ X : ℝ, exp (exp k) ≤ X → ∀ B : Finset ℕ,
    (∀ p ∈ B, Nat.Prime p) → (B.card:ℝ) ≤ (scale γ β k X B).Z →
    f k (scale γ β k X B)
namespace SmallRadix
variable (A : Set ℕ)
def Growing : Prop :=
  ∀ γ β : ℝ, 0 < γ → log 2 / 2 * γ^2 < β → β < 1 →
    OnScales γ β (fun _ P => Witness A P)
end SmallRadix
end E257

namespace Patterns
open E257

def critical := √(2/log 2)

variable {b : ℕ}

theorem unbounded_of_growing
    (hg : ∀ (f : ℕ → ℤ) (C : ℕ), (∀ n, |f n| ≤ C) → (Function.support f).Infinite →
    (∃ q : ℚ, value b f = q) → SmallRadix.Growing (Function.support f)) :
    UnboundedLayers b := by
  intro f C hf hi hq r
  have g := hg f C hf hi hq 1 (3/4) one_pos (by linarith [log_two_lt_d9]) (by norm_num)
  have h := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))).eventually (eventually_ge_atTop (↑(r+1:ℕ)))
  obtain ⟨k,hk,hk'⟩ := (g.and h).exists
  obtain ⟨n,hn,_,hs,_⟩ := hk (exp (exp k)) le_rfl ∅ (by simp) (by
    simp only [scale,card_empty,Nat.cast_zero]
    positivity)
  refine ⟨n,hn,lt_of_le_of_lt ?_ hs⟩
  simp only [scale,one_mul]
  exact le_trans (Nat.le_succ _) (Nat.le_floor hk')

def tail (b : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑' j : ℕ, (contribution f (m+j+1):ℝ) / (b:ℝ)^(j+1)

structure Integral (b : ℕ) (f : ℕ → ℤ) (Q : ℕ) (u : ℕ → ℤ) : Prop where
  pos : 0 < Q
  hasSum : ∀ m : ℕ, HasSum (fun j : ℕ =>
    (contribution f (m+j+1):ℝ) / (b:ℝ)^(j+1)) ((u m:ℝ)/Q)
  step : ∀ m, u (m+1) = b * u m - Q * contribution f (m+1)

theorem Integral.eqn {f Q u} (hu : Integral b f Q u) (n : ℕ) :
    (u n : ℝ) = Q * tail b f n := by
  have : 0 < Q := hu.pos
  rw [tail,(hu.hasSum n).tsum_eq,mul_div_cancel₀ _ (by positivity)]

theorem integral_tails {f : ℕ → ℤ} {C : ℕ} (hb : 2 ≤ b)
    (hf : ∀ m, |f m| ≤ C) (hr : ∃ q : ℚ, value b f = q) :
    ∃ Q u, Integral b f Q u := by
  obtain ⟨q,hq⟩ := hr
  let u : ℕ → ℤ := Nat.rec q.num fun m z => b * z - q.den * contribution f (m+1)
  have hstep (m) : u (m+1) = b * u m - q.den * contribution f (m+1) := rfl
  refine ⟨q.den,u,q.den_pos,?_,hstep⟩
  intro m
  induction m with
  | zero =>
    have h := (expansion hb hf).2
    rw [hq,Rat.cast_def] at h
    simpa only [Nat.zero_add,show u 0 = q.num from rfl] using h
  | succ m ih =>
    have hn : (b:ℝ) ≠ 0 := by positivity
    have hq' : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have h' := ih.mul_left (b:ℝ)
    have h'' := (hasSum_nat_add_iff (k:=1) (g:=(u (m+1):ℝ)/q.den)
      (f:=fun j : ℕ => (b:ℝ)*((contribution f (m+j+1):ℝ) / (b:ℝ)^(j+1)))).mpr (by
        convert h' using 1
        simp only [sum_range_one,Nat.add_zero,hstep]
        push_cast
        field_simp
        ring)
    apply h''.congr_fun
    intro j
    rw [show m+(j+1)+1 = m+1+j+1 by omega,pow_succ _ (j+1)]
    field_simp

variable (f : ℕ → ℤ)
theorem backward {u : ℕ → ℤ} {D : ℤ}
    (hu : ∀ m, u (m+1) = b * u m - D * contribution f (m+1)) (m K : ℕ) :
    u (m+K) = (b:ℤ)^K * u m - D * ∑ j ∈ range K, (b:ℤ)^(K-1-j) * contribution f (m+j+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc,hu,ih,sum_range_succ]
    have h : (∑ j ∈ range K, (b:ℤ)^(K+1-1-j) * contribution f (m+j+1)) =
        b * ∑ j ∈ range K, (b:ℤ)^(K-1-j) * contribution f (m+j+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show K+1-1-j = K-1-j+1 by omega,pow_succ]
      ring
    rw [h,pow_succ,show K+1-1-K=0 by omega,pow_zero]
    ring
end Patterns
