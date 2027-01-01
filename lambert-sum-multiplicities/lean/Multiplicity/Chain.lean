module
public import Multiplicity.Envelopes

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

variable {F : Distribution} {R I : Rules} {W N J k l : ℕ} {T : ℝ}

structure Setting (F : Distribution) (R I : Rules) (W : ℕ) (T : ℝ) (N J : ℕ) : Prop where
  adm : Admiss T N J I
  sub : ∀ p : ℕ, p.Prime → R p ⊆ I p
  reduced : ∀ p : ℕ, p.Prime → W.Coprime p → Reduced F R p
  major : ∀ p : ℕ, p.Prime → prob R p ≤ frac I p

theorem Setting.conditions (h : Setting F R I W T N J)
    (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    Conditions F R I (remove (chain T N J k l) W) := by
  have hv := (h.adm.chain_valid ht hn hJ hk hu).remove_mod W
  refine ⟨hv,fun p hp => h.reduced p (hv.prime _ hp) ?_,fun p hp => h.major p (hv.prime _ hp)⟩
  rw [mods_remove] at hp
  simpa [keep] using (List.mem_filter.mp hp).2

def Setting.bound (h : Setting F R I W T N J)
    (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    Bound F R (remove (chain T N J k l) W) (exp (l*charge N J))
      (exp ((1025*T/200000)*reserve J k)) := by
  induction l generalizing k with
  | zero =>
    rw [chain,Nat.cast_zero,zero_mul,Real.exp_zero]
    exact Bound.init F R (Real.one_le_exp (mul_nonneg (by positivity) (reserve_nn _ _)))
  | succ l ih =>
    have hy : k ≤ 2*J := by omega
    have hv := h.conditions ht hn hJ hk hu
    have z := ih (k:=k+1) (by omega) (by omega)
    rw [chain] at hv ⊢
    let B := block T N J k
    let B' := {B with ps := B.ps.filter (keep W)}
    let A : ℝ := N*k
    have ha : 1 ≤ A := by unfold A; exact_mod_cast (show 1 ≤ N*k from Nat.mul_pos hn hk)
    have hp : ((2*B'.order+1:ℕ):ℝ) ≤ 1025*A := by
      simp only [B',B,block,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      unfold A at *
      linarith
    have hx := cut_pos ht hn hJ hk
    refine Bound.advance (B:=B') hv z (exp_pos _).le (exp_pos _).le ha
      (Real.one_le_exp hx.le) ?_ ?_ ?_
    · intro p hp'
      have hm := mem_block.mp (show p ∈ (block T N J k).ps from (List.mem_filter.mp hp').1)
      refine ⟨?_,(mem_pool.mp hm).2.2⟩
      unfold A
      exact_mod_cast (card_le_card (h.sub p (mem_pool.mp hm).1)).trans (h.adm k hk hy p hm).2.2
    · have h3 : 3 ≤ exp 3 := by linarith [add_one_le_exp 3]
      have he : A ≤ exp A := by linarith [add_one_le_exp A]
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul h3 (pow_le_pow_left₀ (zero_le_one.trans ha) he _)
          (by positivity) (exp_pos _).le) (exp_pos _).le) ?_
      rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      have h₁ := mul_le_mul_of_nonneg_right hp (zero_le_one.trans ha)
      push_cast at h₁
      unfold A at *
      linarith [(charge_le hn hJ hy).2]
    · rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      have h₁ := mul_le_mul_of_nonneg_right hp hx.le
      unfold A at h₁
      linarith [cutoff_budget ht hn hJ hk]

theorem compare_density {s : Bands} (h : Valid I s)
    (hr : ∀ p : ℕ, p.Prime → prob R p ≤ frac I p) :
    mass I s ≤ density R (remove s W) := by
  rw [mass,density,mods_remove]
  have hu := valid_frac h
  have hm : ∀ p ∈ mods s, prob R p ≤ frac I p := fun p hp => hr p (h.prime p hp)
  generalize mods s = L at hu hm ⊢
  clear h
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    simp only [List.forall_mem_cons] at hu hm
    have h0 := (exp_pos _).le.trans (lower_prod hu.2)
    have hi := ih hu.2 hm.2
    rw [avoid_cons,List.filter_cons]
    split
    · rw [avoid_cons]
      exact mul_le_mul (by linarith [hm.1]) hi h0 (by linarith [hm.1,hu.1])
    · exact (mul_le_of_le_one_left h0 (by linarith [hu.1])).trans hi

def sift (S : Finset ℕ) (W r : ℕ) (R : Rules) (s : Bands) :=
  S.filter fun x => x ≡ r [MOD W] ∧ ∀ p ∈ mods s, x%p ∉ R p

theorem count_sift (S : Finset ℕ) (W r : ℕ) (R : Rules) (s : Bands) :
    count S W r (out R s) = (sift S W r R s).card := by
  unfold count out sift
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  rw [avoid_indicator]
  by_cases hx : x ≡ r [MOD W] <;> simp [hx]

theorem Setting.lower {r : ℕ} (h : Setting F R I W T N J)
    (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hw : 0 < W) (hr : r.Coprime W)
    (he : W.Coprime F.e) (hy : W * exp (T/10) ≤ F.Y)
    (herr : 8 * exp ((2*(J:ℝ))*charge N J) * bank F W (mods (remove (bands T N J) W)).prod ≤
      (F.S.card:ℝ)/W.totient * density R (remove (bands T N J) W)) :
    (F.S.card:ℝ)/W.totient * density R (remove (bands T N J) W) ≤
      2*(sift F.S W r R (remove (bands T N J) W)).card := by
  let s := remove (bands T N J) W
  have hu : 1+2*J ≤ 2*J+1 := by omega
  let z := h.bound ht hn hJ (show 0<1 by decide) hu
  have hv := h.conditions ht hn hJ (show 0<1 by decide) hu
  have hs : loss s ≤ 1/4 := by
    have hl : loss s = loss (bands T N J) := by simp [s,loss,remove,Function.comp_def,Band.eps]
    rw [hl]
    exact (chain_loss T N J 1 (2*J)).trans (by norm_num)
  have h1 : 3/4 * density R s ≤ z.u-z.d := by
    have hh := mul_le_mul_of_nonneg_right hs (hv.pos.le.trans z.major)
    have hd : z.d ≤ loss s * z.u := z.small
    have hm : density R s ≤ z.u := z.major
    linarith only [hd,hm,hh]
  have hc : W.Coprime (mods s).prod := by
    unfold s
    rw [mods_remove]
    exact Nat.coprime_list_prod_right_iff.mpr fun p hp => by
      simpa [keep] using (List.mem_filter.mp hp).2
  have hy' : W * exp ((1025*T/200000)*reserve J 1) ≤ F.Y :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show (1025*T/200000)*reserve J 1 ≤ T/10 by
        linarith [mul_le_mul_of_nonneg_left (reserve_start hJ) ht.le])) (Nat.cast_nonneg W)).trans hy
  have h2 := (abs_le.mp (z.upper W r hw hc he hy' hr)).1
  have h3 := (abs_le.mp (z.err W r hw hc he hy' hr)).2
  have h4 : count F.S W r z.U - count F.S W r (out R s) ≤ count F.S W r z.D₁ := by
    unfold count
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => by split; exact z.gap x; simp
  rw [count_sift] at h4
  push_cast at h2 h3
  linarith! only [h2,h3,h4,herr,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (F.S.card:ℝ)/W.totient by positivity)]

end
end Multiplicity.Primes
