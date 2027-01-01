module
public import Multiplicity.Classes

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter
noncomputable section

def steps (T : ℝ) := ⌈T^((1:ℝ)/10)⌉₊
def budget (J : ℕ) := 2*(J:ℝ)*charge 8 J

structure Scale (W J : ℕ) (γ T : ℝ) : Prop where
  big : 1 < T
  pos : 0 < J
  long : T ≤ (J:ℝ)^10
  depth_le : 100*log T ≤ J
  room : Room T 8 J
  wide : (W:ℝ) ≤ edge T
  cost : 16*T*W ≤ exp (budget J)
  fit : 3*budget J ≤ γ*√T
  short : budget J ≤ T/10

variable {W J X : ℕ} {γ T : ℝ}

theorem scales (W : ℕ) (hγ : 0 < γ) : ∀ᶠ T : ℝ in atTop, Scale W (steps T) γ T := by
  let a : ℝ := 1/10
  have ha : 0 < a := by unfold a; norm_num
  have ht := tendsto_rpow_atTop ha
  have hl := (isLittleO_log_rpow_atTop ha).def (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [hl,eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop (1600000*(W:ℝ)),
    ht.eventually (eventually_ge_atTop (1000000000:ℝ)),
    ht.eventually (eventually_ge_atTop (30000000/γ))] with T hlog hT hw h1 h2
  let u : ℝ := T^a
  have h0 := zero_lt_one.trans hT
  change 1000000000 ≤ u at h1
  change 30000000/γ ≤ u at h2
  rw [Real.norm_of_nonneg (log_pos hT).le,Real.norm_of_nonneg (by positivity)] at hlog
  have hu : 1 ≤ u := by linarith
  have hi : u ≤ (steps T:ℝ) := Nat.le_ceil _
  have hj : (steps T:ℝ) ≤ 2*u := by
    have hh : (steps T:ℝ) < u+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have ht₁ : u^10 = T := by
    unfold u a
    rw [← Real.rpow_mul_natCast h0.le]
    norm_num
  have ht₂ : u^5 = √T := by
    unfold u a
    rw [← Real.rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
    norm_num
  have hJ : 0 < steps T := Nat.ceil_pos.mpr (by positivity)
  have hJ' : 100*log T ≤ (steps T:ℝ) := by change log T ≤ 1/100*u at hlog; linarith
  have hl₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hj 3
  have hl₂ : 1000000000*u^3 ≤ T := by
    rw [← ht₁]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u^3)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ hu (by decide))
  have hr : Room T 8 (steps T) := by unfold Room; norm_num; linarith
  refine ⟨hT,hJ,ht₁.symm.le.trans (pow_le_pow_left₀ (by positivity) hi _),hJ',hr,?_,?_,?_,?_⟩
  · exact le_trans (by linarith) (add_one_le_exp (T/1600000))
  · have hb : 16+2*log T ≤ budget (steps T) := by
      have hp : (1:ℝ) ≤ steps T := hu.trans hi
      have hh := pow_le_pow_right₀ hp (show 1 ≤ 3 by decide)
      unfold budget charge
      norm_num at *
      linarith
    have hW : (W:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) W]
    refine (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 16*T)).trans ?_
    refine le_trans ?_ (Real.exp_le_exp.mpr hb)
    rw [Real.exp_add,two_mul,Real.exp_add,exp_log h0,← mul_assoc]
    gcongr
    linarith [add_one_le_exp 16]
  · rw [← ht₂]
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp h2)
      (by positivity : 0 ≤ u^3)
    have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 4 ≤ 5 by decide)) hγ.le
    unfold budget charge
    norm_num
    linarith [show 0 ≤ u^3 by positivity]
  · unfold Room at hr
    unfold budget charge
    norm_num at hr ⊢
    linarith

theorem Scale.cover (h : Scale W J γ T) {p : ℕ} (hp : p.Prime)
    (hz : (p:ℝ) ≤ edge T) : p ∈ mods (bands T 8 J) := by
  have ht := h.big
  have hJ0 := h.pos
  have hJ1 := h.depth_le
  have hn : 0 < 8 := by decide
  apply (chain_mem (zero_lt_one.trans ht) hn hJ0 (show 0 < 1 by decide) (l:=2*J)).mpr
  refine ⟨hp,lt_of_lt_of_le ?_ (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le),by rwa [edge_eq hJ0]⟩
  have h0 := zero_lt_one.trans ht
  have hT : T ≤ (2:ℝ)^J := by
    have hl : log T ≤ (J:ℝ)*(1/2) := by linarith [log_pos ht]
    calc
      T = exp (log T) := (exp_log h0).symm
      _ ≤ exp ((J:ℝ)*(1/2)) := exp_le_exp.mpr hl
      _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_half_le_two _
  have h2 : T ≤ divisor J (1+2*J) := by
    rw [divisor,ite_eq_right (by omega)]
    exact hT.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show J ≤ 1+2*J-J by omega)).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by exact_mod_cast hJ0))))
  refine lt_of_lt_of_le (exp_lt_exp.mpr ?_) exp_half_le_two
  unfold cut
  apply (div_lt_iff₀ (mul_pos (by positivity) (h0.trans_le h2))).mpr
  have hh := le_mul_of_one_le_left (h0.trans_le h2).le (show (1:ℝ) ≤ (8:ℕ) by exact_mod_cast hn)
  linarith

end
end Multiplicity.Primes
