module
public import NormalLambert.Ordinary
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace NormalLambert
open Finset Filter
open scoped Classical Topology
noncomputable section

def smooth (k : ℕ) (g : ℕ → ℝ) (u : ℕ) : ℝ := (∑ j ∈ range k, g (u+j))/k

def mix (k : ℕ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => g
  | n+1 => smooth k (mix k g n)

def Bounded (r : ℝ) (g : ℕ → ℝ) := ∀ u, |g u| ≤ r

structure Centred (b : ℕ) (g : ℕ → ℝ) : Prop where
  periodic : ∀ u v, u ≡ v [MOD b] → g u = g v
  zero : ∀ u, (∑ j ∈ range b, g (u+j)) = 0

variable {b k n i j : ℕ} {g : ℕ → ℝ} {r : ℝ}

lemma one_lt' (hk : 2 ≤ k) : (1:ℝ) < k := by exact_mod_cast hk

lemma Bounded.smooth (hg : Bounded r g) (hk : 2 ≤ k) :
    Bounded r (NormalLambert.smooth k g) := by
  have hp : (0:ℝ) < k := by linarith [one_lt' hk]
  intro u
  rw [NormalLambert.smooth,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hg (u+j))).trans
    (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

lemma Centred.smooth (hg : Centred b g) (k : ℕ) :
    Centred b (NormalLambert.smooth k g) := by
  constructor
  · intro u v h
    unfold NormalLambert.smooth
    congr 1
    exact sum_congr rfl (fun j _ => hg.periodic _ _ (h.add_right j))
  · intro u
    unfold NormalLambert.smooth
    rw [← sum_div,sum_comm]
    have he (i : ℕ) : (∑ j ∈ range b, g (u+j+i)) = 0 := by
      simp_rw [show ∀ j : ℕ, u+j+i=u+i+j from fun j => by omega]
      exact hg.zero _
    simp only [he,sum_const_zero,zero_div]

lemma Centred.neg (hg : Centred b g) : Centred b (fun i => -g i) := by
  exact ⟨fun u v h => congrArg Neg.neg (hg.periodic u v h),fun u => by
    rw [sum_neg_distrib,hg.zero,neg_zero]⟩

lemma mix_right (k n : ℕ) (g : ℕ → ℝ) : mix k g (n+1) = mix k (smooth k g) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (smooth k) ih

lemma mix_add (k n m : ℕ) (g : ℕ → ℝ) : mix k g (m+n) = mix k (mix k g m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc,mix,ih,mix]

lemma Centred.mixed (hg : Centred b g) (k n : ℕ) : Centred b (mix k g n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact ih.smooth k

lemma Bounded.mixed (hg : Bounded r g) (hk : 2 ≤ k) (n : ℕ) : Bounded r (mix k g n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact ih.smooth hk

lemma mix_neg (g : ℕ → ℝ) (k n u : ℕ) :
    mix k (fun i => -g i) n u = -mix k g n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [mix,mix,smooth,smooth]
    simp only [ih,sum_neg_distrib,neg_div]

lemma smooth_drop (hk : 2 ≤ k) (hg : Bounded r g) (hi : i < k) (u : ℕ) :
    r-g (u+i) ≤ k*(r-smooth k g u) := by
  have hp : (0:ℝ) < k := by linarith [one_lt' hk]
  have h : r-g (u+i) ≤ ∑ j ∈ range k, (r-g (u+j)) :=
    single_le_sum (f:=fun j => r-g (u+j))
      (fun j _ => sub_nonneg.mpr ((le_abs_self _).trans (hg _))) (mem_range.mpr hi)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  rw [smooth,mul_sub,mul_div_cancel₀ _ hp.ne']
  exact h

lemma mix_drop (hk : 2 ≤ k) (hg : Bounded r g) (hi : i ≤ n) (u : ℕ) :
    r-g (u+i) ≤ (k:ℝ)^n*(r-mix k g n u) := by
  induction n generalizing i u with
  | zero => simp [Nat.eq_zero_of_le_zero hi,mix]
  | succ n ih =>
    obtain ⟨j,hj,l,hl,rfl⟩ : ∃ j < k, ∃ l ≤ n, i = j+l := by
      cases i with
      | zero => exact ⟨0,by omega,0,by omega,rfl⟩
      | succ i => exact ⟨1,by omega,i,by omega,by omega⟩
    rw [← add_assoc,pow_succ,mul_assoc,mix]
    exact (ih hl (u+j)).trans (mul_le_mul_of_nonneg_left
      (smooth_drop hk (hg.mixed hk n) hj u) (by positivity))

lemma mix_upper (hb : 2 ≤ b) (hk : 2 ≤ k) (hg : Centred b g) (hr : Bounded r g) (u : ℕ) :
    mix k g b u ≤ r * (1-1/(k:ℝ)^b) := by
  have he : ∃ i ∈ range b, g (u+i) ≤ 0 := by
    by_contra! h
    exact (hg.zero u).not_gt (sum_pos h (nonempty_range_iff.mpr (by omega)))
  obtain ⟨i,hi,hu⟩ := he
  have hp : (0:ℝ) < k := by linarith [one_lt' hk]
  have ht := mix_drop hk hr (mem_range.mp hi).le u
  field_simp
  linarith

lemma contract (hb : 2 ≤ b) (hk : 2 ≤ k) (hg : Centred b g) (hr : Bounded r g) :
    Bounded (r * (1-1/(k:ℝ)^b)) (mix k g b) := by
  have hn : Bounded r (fun i => -g i) := fun i => by rw [abs_neg]; exact hr i
  intro u
  refine abs_le.mpr ⟨?_,mix_upper hb hk hg hr u⟩
  have h := mix_upper hb hk hg.neg hn u
  rw [mix_neg] at h
  linarith

lemma mixing (hb : 2 ≤ b) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g, Centred b g → Bounded 1 g → Bounded ε (mix k g n) := by
  let ρ := 1-1/(k:ℝ)^b
  have h₁ := one_lt_pow₀ (one_lt' hk) (show b ≠ 0 by omega)
  have h₂ : 0 ≤ ρ := sub_nonneg.mpr ((div_le_one (by linarith)).mpr h₁.le)
  have h₃ : ρ < 1 := sub_lt_self _ (one_div_pos.mpr (by linarith))
  obtain ⟨t,ht⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one h₂ h₃).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨b*t,?_⟩
  rintro n hn g hg hr
  have claim (j : ℕ) : Bounded (ρ^j) (mix k g (b*j)) := by
    induction j with
    | zero => simpa only [mul_zero,pow_zero,mix]
    | succ j ih =>
      rw [Nat.mul_succ,mix_add,pow_succ]
      exact contract hb hk (hg.mixed k _) ih
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [mix_add]
  exact fun i => ((claim t).mixed hk m i).trans (le_of_lt ht)

end
end NormalLambert
