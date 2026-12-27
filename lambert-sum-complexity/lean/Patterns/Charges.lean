module
public import Patterns.Survivors

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Adapted from C. M. Hong's Lean certificate for Erdős Problem 257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0), with a common
   sample, variable marker depth, and simultaneous independent bits. -/
namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}
namespace Trial
variable (d : Trial g T)

open Grid Grid.Draw
def Late (_g : Game A a t L X B σ) := K+1+16*weight s t (Fintype.card B.Idx) ≤ H

lemma helper (hj : 1 ≤ j) :
    ((j:ℝ)+1)*(j+2)*exp ((n:ℝ)/16) ≤ charge 0 j n := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold Grid.charge
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast; nlinarith

theorem gcd_charge (h : Late g) (i : B.Idx) (hj : j = K+1+n) (hl : H < j) :
    tau (Nat.gcd (d.v i j) g.W) ≤ charge 0 j n := by
  rw [← d.gcd_y i j 0]
  apply (g.tau_bound (d.residue i j 0)).trans
  apply le_trans _ (helper (by omega))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let w := weight s t (Fintype.card B.Idx)
  rw [← exp_log (by positivity : (0:ℝ)<2^w),log_pow]
  apply exp_le_exp.mpr
  have h1 : (16:ℝ)*w ≤ n := by exact_mod_cast (by unfold w; unfold Late at h; omega : 16*w ≤ n)
  change (w:ℝ)*log 2 ≤ _
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α:=ℝ) w]

def blank (i : B.Idx) (j z : ℕ) :=
  if σ i = true ∧ j = L then (0:ℝ) else (F A (d.m i z+j):ℝ)

theorem blank_le (i : B.Idx) (j z : ℕ) : d.blank i j z ≤ (F A (d.m i z+j):ℝ) := by
  unfold blank; split
  · exact (F_bound A _).1
  · exact le_rfl

theorem point (h : Late g) (i : B.Idx) (hj : j = K+1+n) (z : ℕ) :
    d.blank i j z ≤ charge 0 j n * tau (quotient (d.v i j) g.W z) := by
  unfold blank
  split
  · unfold tau Grid.charge; positivity
  next ho =>
    refine (F_bound A _).2.trans ?_
    by_cases hl : j ≤ H
    · have he : (if j = L then g.d i else 1) = 1 := by
        split
        next e => exact g.marks.off i (Bool.eq_false_iff.mpr fun h => ho ⟨h,e⟩)
        · rfl
      rw [d.signal (by omega) hl,he,mul_one]
      apply (tau_mul _ _).trans
      apply mul_le_mul_of_nonneg_right _ (by unfold tau; positivity)
      refine (tau_le_self _).trans ((Nat.cast_le.mpr (g.origin.growth j)).trans ?_)
      push_cast
      exact (le_mul_of_one_le_right (by positivity)
        (one_le_exp (by positivity))).trans (helper (by omega))
    · have hy : d.m i z+j ∣ d.y i j z := by rw [y,d.identity]; exact dvd_mul_left _ _
      have hp : d.y i j z ≠ 0 := by rw [y,d.identity]; exact (Nat.mul_pos (prodpos (B:=B) i) (by omega)).ne'
      have ht : tau (d.m i z+j) ≤ tau (d.y i j z) := by
        apply Nat.cast_le.mpr
        apply card_le_card
        exact fun a ha => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans hy,hp⟩
      refine ht.trans ?_
      rw [y,val_factor]
      exact (tau_mul _ _).trans (mul_le_mul_of_nonneg_right (d.gcd_charge h i hj (by omega))
        (by unfold tau; positivity))
theorem deep_aux (h : Space g T)
    (hj : j = K+1+n) (hd : depth T < j) :
    T ^ 2 ≤ exp ((n:ℝ)/16) := by
  have he : (j:ℝ) ≤ 2*n := by exact_mod_cast (by have := h.deep; have := g.low; have := g.high; omega : j ≤ 2*n)
  have hh : 100*log T ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hd.le)
  have := h.high
  rw [← exp_log (by positivity : 0 < T ^ 2),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) n]



theorem quot_mean (h : Space g T) (i : B.Idx) (hj : j = K+1+n)
    (hs : (j:ℝ) ≤ √(exp T)) :
    ∑ z ∈ d.S, tau (quotient (d.v i j) g.W z) ≤
    meanBound (rows B) j * charge 0 j n ^ 2 * exp ((n:ℝ)/16) * d.S.card := by
  have hjp : 1 ≤ j := by omega
  have h1 := one_le_pow₀ (n:=2) (charge_one 0 n hjp)
  have h2 := one_le_exp (by positivity : 0 ≤ (n:ℝ)/16)
  have h3 : 0 ≤ meanBound (rows B) j := by unfold meanBound; positivity
  have hb := d.bounded i j hjp hs
  by_cases hd : j ≤ depth T
  · apply le_trans (b:=meanBound (rows B) j * charge 0 j n ^ 2 * d.S.card) _ <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h2) (by positivity)
    exact (d.col.short h.high (positive B) (Sum.inl i) hjp hd hb).trans <|
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h3 h1) (by positivity)
  · have hm : 132 ≤ meanBound (rows B) j := by
      refine le_trans ?_ (mb_lo (positive B) hjp)
      have h4 : (1:ℝ) ≤ j := by exact_mod_cast hjp
      linarith [one_le_pow₀ (n:=2) h4]
    exact (unrestricted_mean h.high.le g.pos d.col.classes hb).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hm.trans (le_mul_of_one_le_right h3 h1))
        (deep_aux h hj (by omega)) (by positivity) (by positivity)) (by positivity))

theorem all_mean (h : Space g T) (i : B.Idx) (hj : j = K+1+n)
    (hl : Late g) :
    ∑ z ∈ d.S, d.blank i j z ≤ Grid.Draw.price 0 (rows B) K * coeff n * d.S.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Grid.Draw.combine 0 (rows B) hj) (by positivity))
  have hjp : 1 ≤ j := by omega
  have hc := charge_one 0 n hjp
  by_cases hs : (j:ℝ) ≤ √(exp T)
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.quot_mean h i hj hs) (by linarith))
    rw [mul_sum]
    exact sum_le_sum fun z _ => d.point hl i hj z
  · rw [mul_comm _ (d.S.card:ℝ),← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun z hz => (d.blank_le i j z).trans <| ((F_bound A _).2.trans (tau_le_self _)).trans ?_
    have hJ : (1:ℝ) ≤ j := by exact_mod_cast hjp
    have hX : exp T ≤ (j:ℝ)^2 := (sqrt_le_iff.mp (le_of_not_ge hs)).2
    have hm := mb_lo (positive B) hjp
    have h0 : 0 ≤ meanBound (rows B) j := by unfold meanBound; positivity
    rw [Nat.cast_add]
    refine le_trans (b:=meanBound (rows B) j) ?_ (le_mul_of_one_le_left (by positivity) hc |>.trans' ?_)
    · nlinarith [d.small i z hz]
    · exact (le_mul_of_one_le_right h0 (one_le_pow₀ (n:=2) hc)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity)))

end Trial
end Signal

end Patterns
