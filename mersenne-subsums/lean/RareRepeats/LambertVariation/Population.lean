module

public import RareRepeats.LambertVariation.Stratified

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

variable {A : Rules} {S : Finset ℕ} {t : ℝ}

def penalty (d : ℕ) : ℝ := 2^d.primeFactors.card

theorem Fit.delete (h : Fit A S) (d : ℕ) :
    vol A (S \ d.primeFactors) ≤ vol A S * penalty d := by
  let T := d.primeFactors
  have hv : vol A (S \ T) * vol A (S ∩ T) = vol A S := by
    rw [vol,vol,← prod_union (disjoint_sdiff_inter S T),sdiff_union_inter];rfl
  have hx : 1 ≤ vol A (S ∩ T)*penalty d := by
    have h1 : 1 ≤ vol A (S ∩ T)*2^(S ∩ T).card := by
      unfold vol
      rw [← prod_const,← prod_mul_distrib]
      exact one_le_prod₀ fun p hp => by linarith [h.rate_le (mem_inter.mp hp).1]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (card_le_card inter_subset_right))
      (h.sub inter_subset_left).vol_pos.le)
  have hh := mul_le_mul_of_nonneg_left hx (h.sub (show S \ T ⊆ S from sdiff_subset)).vol_pos.le
  rwa [mul_one,← mul_assoc,hv] at hh

theorem Legal.lower (h : Legal A S 1 t) (ht : 1 ≤ t) (R W a : ℕ) (hw : 0 < W)
    (hc : ∀ p ∈ S, W.Coprime p) :
    (R:ℝ)/W*(vol A S * (15/16))-exp (4096*t) ≤ test R W a (allow A S) := by
  obtain ⟨_,⟨D⟩⟩ := stratified h ht
  have hh := (abs_le.mp (D.lower.dist R W a hw hc)).1
  have hy := (abs_le.mp D.below).1
  refine le_trans ?_ (test_mono R W a D.low)
  linarith [mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ R/W)]

theorem Legal.upper (h : Legal A S 1 t) (ht : 1 ≤ t) (R W a d : ℕ) (hw : 0 < W)
    (hc : ∀ p ∈ S, W.Coprime p) (hd : 0 < d) :
    test R (W*d) a (allow A S) ≤
      (R:ℝ)/W*vol A S*(2*penalty d/d)+exp (4096*t) := by
  let T := S \ d.primeFactors
  have hs : T ⊆ S := sdiff_subset
  obtain ⟨_,⟨D⟩⟩ := stratified (h.sub hs) ht
  have hp : ∀ p ∈ T, (W*d).Coprime p := by
    intro p hh
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hh
    have h₃ := h.fit.primes p h₁
    exact Nat.coprime_mul_iff_left.mpr ⟨hc _ h₁,(h₃.coprime_iff_not_dvd.mpr
      (fun e => h₂ (Nat.mem_primeFactors.mpr ⟨h₃,e,hd.ne'⟩))).symm⟩
  have hu := (abs_le.mp (D.upper.dist R (W*d) a (Nat.mul_pos hw hd) hp)).2
  have hv : D.x ≤ 2*(vol A S * penalty d) := by
    have hv : 0 < vol A T := (h.fit.sub hs).vol_pos
    have hx : vol A T ≤ vol A S * penalty d := h.fit.delete _
    linarith [(abs_le.mp D.above).2]
  have h₁ : ∀ n, allow A S n ≤ D.u n := fun n =>
    (mark_le fun w p h => w p (hs h)).trans (D.high n)
  have he : (R:ℝ)/W*vol A S*(2*penalty d/d) = R/(↑(W*d:ℕ):ℝ)*(2*(vol A S*penalty d)) := by
    push_cast; field_simp
  rw [he]
  exact (test_mono R (W*d) a h₁).trans
    (by linarith [mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ R/↑(W*d:ℕ))])

structure Sample where
  t : ℝ
  R : ℕ
  W : ℕ
  a : ℕ
  A : Rules
  S : Finset ℕ
  ht : 1 ≤ t
  hR : exp (65536*t) ≤ R
  hw : 0 < W
  small : (W:ℝ) ≤ exp t
  coprime : ∀ p ∈ S, W.Coprime p
  legal : Legal A S 1 t

namespace Sample
variable (D : Sample)

def base := (D.R:ℝ)/D.W * vol D.A D.S
def pass (n : ℕ) := n ≡ D.a [MOD D.W] ∧ ∀ p ∈ D.S, n%p ∉ D.A p
def pool := (range D.R).filter D.pass

theorem base_lb : exp (64000*D.t) ≤ D.base := by
  have ht := D.ht
  have hp : 0 < D.t := by linarith
  have hs : √D.t ≤ D.t := sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  have hw := D.hw
  have h₁ := (div_le_div_of_nonneg_right D.hR (exp_pos D.t).le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg D.R) (by positivity) D.small)
  have h₂ := (stratified D.legal ht).1
  refine le_trans ?_ (mul_le_mul h₁ h₂ (exp_pos _).le (by positivity))
  rw [← exp_sub,← exp_add,exp_le_exp]
  linarith

theorem remainder : exp (4096*D.t) ≤ D.base * exp (-59000*D.t) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.base_lb (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith [D.ht]

theorem size : D.base/2 ≤ D.pool.card := by
  have h : (D.pool.card:ℝ) = test D.R D.W D.a (allow D.A D.S) := by
    simp only [pool,test,allow,mark_pair,count_mark]
    congr 2
    ext; simp [pass]
  have he := D.legal.lower D.ht D.R D.W D.a D.hw D.coprime
  have hb : exp (4096*D.t) ≤ D.base/4 := by
    have hx : 4 ≤ exp (64000*D.t-4096*D.t) := by
      linarith [add_one_le_exp (64000*D.t-4096*D.t),D.ht]
    rw [exp_sub,le_div_iff₀ (exp_pos _)] at hx
    linarith [D.base_lb]
  unfold base at hb ⊢
  linarith

theorem pos : 0 < D.pool.card := by
  have hh := D.base_lb
  have : 0 < (D.pool.card:ℝ) := by linarith [D.size,exp_pos (64000*D.t)]
  exact_mod_cast this

end Sample
end LambertVariation.Sieve
