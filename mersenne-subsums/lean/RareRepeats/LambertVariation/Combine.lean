module

public import RareRepeats.LambertVariation.Band
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {A : Rules} {S T : Finset ℕ} {B C ε δ : ℝ}

theorem Bounds.relax (H : Bounds A S B ε) (hb : B ≤ C) (he : ε ≤ δ) :
    Nonempty (Bounds A S C δ) :=
  ⟨⟨H.u,H.l,H.x,H.y,H.high,H.low,H.upper.weaken (Subset.refl _) hb,
    H.lower.weaken (Subset.refl _) hb,H.above.trans he,H.below.trans he⟩⟩

theorem allow_mul (A : Rules) (S T : Finset ℕ) (n : ℕ) :
    allow A (S ∪ T) n = allow A S n * allow A T n := by
  simp only [allow,mark_pair,mem_union]
  congr 1
  exact propext ⟨fun h => ⟨fun p hp => h p (.inl hp),fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem rel_mul {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hε : 0 ≤ ε) (hδ : δ ≤ 1)
    (hx : |x-u| ≤ ε*u) (hy : |y-v| ≤ δ*v) :
    |x*y-u*v| ≤ (2*ε+δ)*(u*v) := by
  have h : |y| ≤ 2*v := by
    rw [abs_le] at hy ⊢
    have := mul_le_mul_of_nonneg_right hδ hv
    constructor <;> linarith
  rw [show x*y-u*v=(x-u)*y+u*(y-v) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hu]
  refine (add_le_add (mul_le_mul hx h (abs_nonneg _) (mul_nonneg hε hu))
    (mul_le_mul_of_nonneg_left hy hu)).trans_eq ?_
  ring

/-- The lower expression L₁U₂ − U₁(U₂−L₂) works even with negative lower bounds. -/
theorem Bounds.combine (H : Bounds A S B (ε*vol A S)) (G : Bounds A T C (δ*vol A T))
    (h : Disjoint S T) (hs : Fit A S) (ht : Fit A T) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) (hδ : δ ≤ 1) :
    Nonempty (Bounds A (S ∪ T) (3*(B*C)) ((6*ε+3*δ)*vol A (S ∪ T))) := by
  have hv : vol A (S ∪ T) = vol A S * vol A T := prod_union h
  have hv₀ := hs.vol_pos
  have hv₁ := ht.vol_pos
  have hm {x y : ℝ} (hx : |x-vol A S| ≤ ε*vol A S) (hy : |y-vol A T| ≤ δ*vol A T) :
      |x*y-vol A (S ∪ T)| ≤ (2*ε+δ)*vol A (S ∪ T) := by
    rw [hv]
    exact rel_mul hv₀.le hv₁.le he hδ hx hy
  have hu := H.upper.mul G.upper h hc ht.primes
  have hl := H.lower.mul G.upper h hc ht.primes
  have hr := H.upper.mul G.lower h hc ht.primes
  have h1 := hm H.above G.above
  have h2 := hm H.below G.above
  have h3 := hm H.above G.below
  refine ⟨⟨H.u*G.u,H.l*G.u-(H.u*G.u-H.u*G.l),
    H.x*G.x,H.y*G.x-(H.x*G.x-H.x*G.y),?_,?_,?_,?_,?_,?_⟩⟩
  · intro n
    rw [allow_mul]
    exact mul_le_mul (H.high n) (G.high n) (mark_nn _) ((mark_nn _).trans (H.high n))
  · intro n
    rw [allow_mul,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply]
    have ha : 0 ≤ allow A S n := mark_nn _
    have hp := ha.trans (H.high n)
    have hq : 0 ≤ G.u n := (mark_nn _).trans (G.high n)
    nlinarith only [mul_le_mul_of_nonneg_right (H.low n) hq,
      mul_le_mul_of_nonneg_left (G.low n) hp,
      mul_nonneg (sub_nonneg.mpr (H.high n)) (sub_nonneg.mpr (G.high n))]
  · exact hu.weaken (Subset.refl _) (by linarith [mul_nonneg hb hc])
  · exact (hl.sub (hu.sub hr)).weaken (Subset.refl _) (by linarith)
  · apply h1.trans
    rw [hv]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith

def mass (A : Rules) (S : Finset ℕ) := ∑ p ∈ S, rate A p

theorem Fit.floor (h : Fit A S) : exp (-2 * mass A S) ≤ vol A S := by
  rw [mass,mul_sum,exp_sum]
  apply prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro p hp
  have h1 := h.rate_le hp
  have h2 := rate_nn A p
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (2*rate A p))
    (show 0 ≤ 1-rate A p by linarith)
  nlinarith

theorem bulk_le (A : Rules) (S : Finset ℕ) : bulk A S ≤ exp (2*mass A S) := by
  rw [mass,mul_sum,exp_sum]
  exact prod_le_prod₀ (fun p _ => by linarith [rate_nn A p])
    fun p _ => by rw [add_comm]; exact add_one_le_exp _

theorem relative_band (h : Fit A S) {k : ℕ} (hk : 16*mass A S ≤ k) :
    Nonempty (Bounds A S (cost A S^k) (exp (-(k:ℝ)/4)*vol A S)) := by
  obtain ⟨D⟩ := approximate h k
  apply D.relax le_rfl
  have half : (1/2:ℝ) ≤ exp (-1/2) := by
    rw [show (-1:ℝ)/2= -(1/2) by ring,exp_neg,le_inv_comm₀ (by norm_num) (by positivity)]
    have := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    exact this
  refine (mul_le_mul (bulk_le A S) (pow_le_pow_left₀ (by norm_num) half k)
    (by positivity) (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  linarith

end LambertVariation.Sieve
