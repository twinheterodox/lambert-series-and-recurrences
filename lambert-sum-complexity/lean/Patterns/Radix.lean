module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- Branch257 -/
/- Formal commutative monomials in descending order of stages (lines 180–206).
   Each triple stores the exponents of alpha, Delta and Q. -/
open Finset
namespace E257.Branch

abbrev Word := List (ℕ × ℕ × ℕ)
def times (a b : Word) : Word := List.zipWith (· + ·) a b

/-- The linear branch or the product of two independent previous monomials. -/
def mono (L : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | k+1 => (mono L k).image (fun x => (1,0,0) :: x) ∪
      ((range L) ×ˢ (mono L k ×ˢ mono L k)).image
        (fun z => (0,1,z.1) :: times z.2.1 z.2.2)

/-- Possible exponent records starting with w factors. -/
def codes (L : ℕ) : ℕ → ℕ → Finset Word
  | 0, _ => {[]}
  | k+1, w => (range (w+1)).biUnion fun u =>
      ((range ((L-1)*u+1)) ×ˢ codes L k (w+u)).image
        (fun z => (w-u,u,z.1) :: z.2)

theorem next {L k w u v : ℕ} {x : Word} (h : u ≤ w) (hv : v ≤ (L-1)*u)
    (hx : x ∈ codes L k (w+u)) :
    (w-u,u,v) :: x ∈ codes L (k+1) w := by
  rw [codes]
  exact mem_biUnion.mpr ⟨u,mem_range.mpr (by omega),
    mem_image.mpr ⟨(v,x),mem_product.mpr ⟨mem_range.mpr (by omega),hx⟩,rfl⟩⟩

theorem multiply {L k w w' : ℕ} {x y : Word}
    (hx : x ∈ codes L k w) (hy : y ∈ codes L k w') :
    times x y ∈ codes L k (w+w') := by
  induction k generalizing w w' x y with
  | zero => simp [codes] at hx hy; simp [hx,hy,times,codes]
  | succ k ih =>
    rw [codes] at hx hy
    obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hx
    obtain ⟨c,hc,hc'⟩ := mem_biUnion.mp hy
    obtain ⟨⟨v,X⟩,hX,rfl⟩ := mem_image.mp ha'
    obtain ⟨⟨t,Y⟩,hY,rfl⟩ := mem_image.mp hc'
    simp only [mem_product,mem_range] at hX hY ha hc
    change (w-a+(w'-c),a+c,v+t) :: times X Y ∈ _
    rw [show w-a+(w'-c) = w+w'-(a+c) by omega]
    apply next (by omega) (by rw [mul_add]; omega)
    rw [show w+w'+(a+c) = w+a+(w'+c) by omega]
    exact ih hX.2 hY.2

theorem encode (L k : ℕ) : mono L k ⊆ codes L k 1 := by
  induction k with
  | zero => simp [mono,codes]
  | succ k ih =>
    intro x hx
    rw [mono,mem_union] at hx
    rcases hx with h|h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact next (w:=1) (u:=0) (by decide) (by simp) (ih hy)
    · obtain ⟨⟨v,y,z⟩,ht,rfl⟩ := mem_image.mp h
      simp only [mem_product,mem_range] at ht
      exact next (w:=1) (u:=1) le_rfl (by simp; omega) (multiply (ih ht.2.1) (ih ht.2.2))

def cost (L w : ℕ) := (w+1)*((L-1)*w+1)
theorem count (L k h w : ℕ) (hw : w ≤ 2^h) :
    (codes L k w).card ≤ ∏ r ∈ range k, cost L (2^(h+r)) := by
  induction k generalizing w h with
  | zero => simp [codes]
  | succ k ih =>
    let B := ∏ r ∈ range k, cost L (2^(h+1+r))
    rw [codes,prod_range_succ']
    refine le_trans card_biUnion_le ?_
    refine le_trans (sum_le_card_nsmul _ _ (((L-1)*2^h+1)*B) ?_) ?_
    · intro u hu
      have hu' := mem_range.mp hu
      refine le_trans card_image_le ?_
      rw [card_product,card_range]
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
        (ih (h+1) (w+u) (by rw [pow_succ]; omega))
    · have eq : (∏ r ∈ range k, cost L (2^(h+(r+1)))) = B :=
        prod_congr rfl (fun r _ => by rw [show h+(r+1)=h+1+r by omega])
      rw [eq,add_zero,card_range,smul_eq_mul]
      calc
        _ ≤ (2^h+1)*(((L-1)*2^h+1)*B) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by unfold cost; ring

theorem monomial_bound (L k : ℕ) :
    (mono L k).card ≤ ∏ r ∈ range k, (2^r+1)*((L-1)*2^r+1) := by
  refine (card_le_card (encode L k)).trans ?_
  simpa [cost] using count L k 0 1 (by simp)

theorem closed_form {L : ℕ} (hp : 0 < L) (k : ℕ) :
    (mono L k).card ≤ (2*L)^k * 2^(k*(k-1)) := by
  refine (monomial_bound L k).trans ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ]
    have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have ht : (L-1)*2^k+1 ≤ L*2^k := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right (2^k) hp
      omega
    calc
      _ ≤ ((2*L)^k * 2^(k*(k-1))) * (2*2^k * (L*2^k)) :=
        Nat.mul_le_mul ih (Nat.mul_le_mul (by omega) ht)
      _ = _ := by
        have e : (k+1)*(k+1-1) = k*(k-1)+k+k := by
          cases k with
          | zero => decide
          | succ k => simp only [Nat.add_sub_cancel]; ring
        rw [e,pow_succ (2*L),pow_add,pow_add]
        ring
end E257.Branch

/- Threshold257 -/
open Real Filter
namespace E257.Branch
noncomputable section

theorem example_margin : log 2 * (1.201:ℝ)^2 < 0.9999 := by
  linarith [log_two_lt_d9]

theorem example_parameter : (1.2:ℝ) < 1 / √(log 2) := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  apply (lt_div_iff₀ (sqrt_pos_of_pos hp)).mpr
  nlinarith [log_two_lt_d9, sq_sqrt hp.le]

theorem growth {L l : ℕ} {K γ β : ℝ} (hL : 0 < L) (hK : 1 ≤ K)
    (hs : (l:ℝ) ≤ γ * √(log K))
    (hc : γ * log (2*L) ≤ (β - log 2 * γ^2) * √(log K)) :
    ((mono L l).card:ℝ) ≤ K^β := by
  have hK' : 0 < K := by linarith
  have hk := log_nonneg hK
  have hlog := log_nonneg (show (1:ℝ) ≤ 2*L by
    have hh : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  have h2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hle : ((mono L l).card:ℝ) ≤ (2*(L:ℝ))^l*2^(l*(l-1)) := by
    exact_mod_cast closed_form hL l
  apply hle.trans
  rw [rpow_def_of_pos hK',← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow]
  have hq : ((l*(l-1) : ℕ):ℝ) ≤ (l:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_left l (Nat.sub_le l 1)
  have hq' : (l:ℝ)^2 ≤ γ^2 * log K := by
    have he : (l:ℝ)^2 ≤ (γ*√(log K))^2 := by
      nlinarith [show (0:ℝ) ≤ l by positivity]
    rwa [mul_pow,sq_sqrt hk] at he
  have h1 := mul_le_mul_of_nonneg_right hs hlog
  have h3 := mul_le_mul_of_nonneg_right hc (sqrt_nonneg (log K))
  rw [mul_assoc (β - _),mul_self_sqrt hk] at h3
  linarith [mul_le_mul_of_nonneg_right (hq.trans hq') h2]

/-- L may be any positive integer sequence bounded by a constant times log² K. -/
theorem asymptotic {γ β C : ℝ} (hg : 0 < γ) (hb : log 2 * γ^2 < β) (hc : 0 < C) :
    ∀ᶠ k : ℕ in atTop, ∀ L l : ℕ, 0 < L → (L:ℝ) ≤ C * (log k)^2 →
    (l:ℝ) ≤ γ * √(log k) → ((mono L l).card:ℝ) ≤ (k:ℝ)^β := by
  let δ := (β - log 2 * γ^2) / (5*γ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hb) (by positivity)
  have h1 := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))))
  have h2 := h1.eventually (isLittleO_log_id_atTop.bound hd)
  have h3 := h1.eventually (eventually_gt_atTop (max 1 (log (2*C)/δ)))
  filter_upwards [h2,h3,eventually_gt_atTop 1] with k hk ht hk1
  intro L l hl hL hs
  have hkp : (1:ℝ) < k := by exact_mod_cast hk1
  have hp := log_pos hkp
  let x := √(log k)
  change max 1 (log (2*C)/δ) < x at ht
  obtain ⟨hx,hc'⟩ := max_lt_iff.mp ht
  have hx0 : 0 < x := by linarith
  change ‖log x‖ ≤ δ * ‖x‖ at hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (log_pos hx).le,abs_of_pos hx0] at hk
  have hh := (div_lt_iff₀ hd).mp hc'
  apply growth hl hkp.le hs
  have hv : 2*(L:ℝ) ≤ 2*C * x^4 := by
    rw [show x^4 = (log (k:ℝ))^2 from by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt hp.le]]
    linarith
  have hv' := log_le_log (by positivity) hv
  rw [log_mul (x:=2*C) (y:=x^4) (by positivity) (by positivity),log_pow] at hv'
  norm_num at hv'
  have he : 5*γ*δ = β - log 2 * γ^2 := by unfold δ; field_simp
  rw [← he]
  change γ * log (2*L) ≤ 5*γ*δ*x
  nlinarith [mul_le_mul_of_nonneg_left
    (show log (2*L) ≤ 5*δ*x by linarith) hg.le]
end
end E257.Branch

/- Arithmetic257 -/
/- Local algebra of a stage. Signed shifts and composite labels are allowed. -/
open Finset
namespace E257.Stage

def digit (K B h z : ℤ) : ℤ := 2*h*z - (2*K+3)*B*z + z^2

theorem collision {K B h z z' : ℤ} :
    digit K B h z = digit K B h z' ↔ z = z' ∨ z+z' = (2*K+3)*B - 2*h := by
  rw [← sub_eq_zero,show digit K B h z - digit K B h z' =
    (z-z') * (z+z'-((2*K+3)*B-2*h)) by unfold digit; ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem reflection (K B j v x q : ℤ) :
    digit K B (j*B+v) (B*x+q) =
      digit K B (j*B+v) (B*(2*K+3-2*j-x)+(-2*v-q)) := by
  apply collision.mpr
  right
  ring

theorem overlap {A B C : Finset ℤ} (hA : A ⊆ C) (hB : B ⊆ C)
    (he : A.card = B.card) (hg : 4*C.card ≤ 5*A.card) :
    3*A.card ≤ 4*(A ∩ B).card := by
  have h := card_le_card (union_subset hA hB)
  have h' := card_union_add_card_inter A B
  omega

def Rough (M d : ℕ) := ∀ p : ℕ, Nat.Prime p → p ∣ d → M < p

theorem small_coprime {M d : ℕ} {x : ℤ} (hr : Rough M d) (hx : x ≠ 0)
    (hb : x.natAbs ≤ M) : d.Coprime x.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpx
  exact not_lt.mpr ((Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hpx).trans hb) (hr p hp hpd)

theorem shifted_coprime {d : ℕ} {x z : ℤ} (hd : ↑d ∣ z)
    (hc : Nat.Coprime d x.natAbs) : Nat.Coprime d (z+x).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpx
  have hpp : (p:ℤ) ∣ z := (Int.natCast_dvd_natCast.mpr hpd).trans hd
  have h : (p:ℤ) ∣ x := by
    simpa using dvd_sub (Int.natCast_dvd.mpr hpx) hpp
  have hh := Nat.dvd_gcd hpd (Int.natCast_dvd.mp h)
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

/-- A squared-label congruence plus an input shift gives the exact label
    factor and a coprime quotient. -/
theorem exact_label {M d : ℕ} {h n c : ℤ} (hr : Rough M d) (hh : h ≠ 0)
    (hb : h.natAbs ≤ M) (hclass : (d:ℤ)^2 ∣ n-c) :
    ∃ q : ℤ, n + ((d:ℤ)*h-c) = (d:ℤ)*q ∧ Nat.Coprime d q.natAbs := by
  obtain ⟨r,hr'⟩ := hclass
  exact ⟨(d:ℤ)*r+h,by linear_combination hr',
    shifted_coprime (dvd_mul_right _ _) (small_coprime hr hh hb)⟩

/-- Formula at lines 238–242. Compare an output y' in the other class to y.
    When they differ by Delta times a nonzero small integer, no prime of the
    other label can divide y. -/
theorem competitor {M d Δ : ℕ} {h n c y r : ℤ} (hr : Rough M d)
    (hd : d.Coprime Δ) (hh : h ≠ 0) (hb : h.natAbs ≤ M)
    (hclass : (d:ℤ)^2 ∣ n-c)
    (he : y = n + ((d:ℤ)*h-c) + Δ*r) (hs : r.natAbs ≤ M) :
    (r = 0 ∧ ∃ q : ℤ, y = (d:ℤ)*q ∧ Nat.Coprime d q.natAbs) ∨
    (r ≠ 0 ∧ Nat.Coprime d y.natAbs) := by
  obtain ⟨q,hq,hcop⟩ := exact_label hr hh hb hclass
  rw [he,hq]
  by_cases h0 : r = 0
  · exact Or.inl ⟨h0,q,by simp [h0],hcop⟩
  · refine Or.inr ⟨h0,shifted_coprime (dvd_mul_right _ _) ?_⟩
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨hd,small_coprime hr h0 hs⟩

theorem difference (Δ C U V U' V' h : ℤ) :
    ((1+Δ*(C+U))*h-Δ*V) - ((1+Δ*(C+U'))*h-Δ*V') =
    Δ*((U-U')*h-(V-V')) := by ring

theorem disjoint_labels {M a b Δ : ℕ} {u : ℤ} (hr : Rough M a)
    (hd : a.Coprime Δ) (hu : u ≠ 0) (hs : u.natAbs ≤ M)
    (he : (b:ℤ) = a + Δ*u) : a.Coprime b := by
  have hh : a.Coprime ((Δ:ℤ)*u).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨hd,small_coprime hr hu hs⟩
  have h := shifted_coprime (dvd_refl (a:ℤ)) hh
  rwa [← he,Int.natAbs_natCast] at h
end E257.Stage

/- SmallRadix257 -/
open Finset Real Filter
namespace E257.SmallRadix
noncomputable section

/-- With the radix in the coefficients, the stage alphabet is mono 1.
    Its third exponent is always zero. -/
theorem reduced_bound (k : ℕ) :
    (Branch.mono 1 k).card ≤ ∏ r ∈ range k, (2^r + 1) := by
  simpa using Branch.monomial_bound 1 k

theorem square_bound (k : ℕ) :
    (Branch.mono 1 k).card ^ 2 ≤ 2^(k*(k+1)) := by
  refine (Nat.pow_le_pow_left (reduced_bound k) 2).trans ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,mul_pow]
    have h : (2:ℕ)^k + 1 ≤ 2^(k+1) := by
      rw [pow_succ]
      have := Nat.one_le_pow k 2 (by decide)
      omega
    refine (Nat.mul_le_mul ih (Nat.pow_le_pow_left h 2)).trans ?_
    rw [← pow_mul,← pow_add,show k*(k+1)+(k+1)*2 = (k+1)*(k+1+1) by ring]

theorem candidate_constant :
    (1.6986:ℝ) < √(2 / log 2) ∧ √(2 / log 2) < (1.6987:ℝ) := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have h1 : (1.6986:ℝ)^2 < 2 / log 2 :=
    (lt_div_iff₀ hp).mpr (by linarith [log_two_lt_d9])
  have h2 : 2 / log 2 < (1.6987:ℝ)^2 :=
    (div_lt_iff₀ hp).mpr (by linarith [log_two_gt_d9])
  have h3 := sq_sqrt (by positivity : 0 ≤ 2 / log 2)
  constructor <;> nlinarith [sqrt_nonneg (2 / log 2)]

theorem reduced_asymptotic {γ β : ℝ}
    (hb : log 2 / 2 * γ^2 < β) :
    ∀ᶠ k : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ γ * √(log k) →
      ((Branch.mono 1 l).card:ℝ) ≤ (k:ℝ)^β := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have hδ : 0 < 2*β - log 2 * γ^2 := by linarith
  have ht := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually (eventually_gt_atTop (γ * log 2 / (2*β-log 2*γ^2))),
    eventually_gt_atTop 1] with k hk hk1
  intro l hl
  have hk' : (1:ℝ) < k := by exact_mod_cast hk1
  have hk0 : (0:ℝ) < k := by linarith
  have hlog := log_pos hk'
  have h : γ * log 2 / (2*β-log 2*γ^2) < √(log k) := hk
  have ha := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp h).le (sqrt_nonneg (log k))
  rw [mul_right_comm (√(log k)),mul_self_sqrt hlog.le] at ha
  have hl2 : (l:ℝ)^2 ≤ γ^2 * log k := by
    have hh : (l:ℝ)^2 ≤ (γ*√(log k))^2 := by
      nlinarith [show (0:ℝ) ≤ l by positivity]
    rwa [mul_pow,sq_sqrt hlog.le] at hh
  have hb' : (2:ℝ)^(l*(l+1)) ≤ ((k:ℝ)^β)^2 := by
    rw [Real.rpow_def_of_pos hk0,← Real.exp_nat_mul,← log_le_iff_le_exp (by positivity),
      log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (add_le_add hl2 hl) hp.le]
  have hh : ((Branch.mono 1 l).card:ℝ)^2 ≤ (2:ℝ)^(l*(l+1)) := by
    exact_mod_cast square_bound l
  nlinarith [hh.trans hb',Real.rpow_pos_of_pos hk0 β]

/-- The coefficient of the dominant old monomial in the second linear
    factor is positive at every retained depth, even at K+1. -/
theorem weight {K j x y : ℤ} (hk : 1 ≤ K) (hj : K+1 ≤ j) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hu : x ≤ 4*K+2) (hv : y ≤ 4*K+2) :
    let r := 2*(j-(K+1))+1
    r ≤ 2*j-(2*K+3)+x+y ∧ 2*j-(2*K+3)+x+y ≤ 8*(K+1)*r := by
  intro r
  have hr : 1 ≤ r := by unfold r; omega
  have h := mul_le_mul_of_nonneg_left hr (show 0 ≤ 8*(K+1)-1 by omega)
  unfold r at *
  constructor <;> linarith

/-- A uniform lower bound on the highest nonzero place. Only the lower
    places are bounded. The sign is chosen by exchanging the two choices. -/
theorem leading_digit (f : ℕ → ℝ) (a : ℕ) (Q r M : ℝ) (hr : 0 < r)
    (hM : 0 ≤ M) (hq : 2*M+2 ≤ Q)
    (hi : r ≤ f a) (hlo : ∀ i < a, -(M*r) ≤ f i) :
    0 < ∑ i ∈ range (a+1), Q^i*f i := by
  have hp : 0 < Q := by linarith
  have ht : ∀ n, n ≤ a → -(r/2)*Q^n ≤ ∑ i ∈ range n, Q^i*f i := by
    intro n
    induction n with
    | zero => intro _; simp; linarith
    | succ n ih =>
      intro hn
      rw [sum_range_succ,pow_succ]
      have h := mul_le_mul_of_nonneg_left (hlo n hn) (show 0 ≤ Q^n by positivity)
      have h' := mul_le_mul_of_nonneg_left hq (show 0 ≤ r * Q^n by positivity)
      linarith [ih (by omega),show 0 ≤ r * Q^n by positivity]
  rw [sum_range_succ]
  linarith [ht a le_rfl,mul_le_mul_of_nonneg_left hi (show 0 ≤ Q^a by positivity),
    show 0 < r*Q^a by positivity]

/-- Signs of integer linear combinations survive evaluation whenever the
    leading value dominates the total absolute coefficient mass below it. -/
theorem dominant {ι : Type*} (s : Finset ι) (c v : ι → ℝ)
    (M a V : ℝ) (hM : 0 ≤ M) (ha : 1 ≤ a)
    (hv : ∀ i ∈ s, |v i| ≤ M) (hs : (∑ i ∈ s, |c i|)*M < V) :
    0 < a*V + ∑ i ∈ s, c i*v i := by
  have hnn : 0 ≤ (∑ i ∈ s, |c i|)*M := by positivity
  have ht : |∑ i ∈ s, c i*v i| < V := by
    refine lt_of_le_of_lt ?_ hs
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)
  have hp := mul_le_mul_of_nonneg_right ha (hnn.trans hs.le)
  linarith [(abs_lt.mp ht).1]

theorem affine_error (a b j : ℤ) :
    a*j+b = (2-j)*(a+b) + (j-1)*(2*a+b) := by ring

theorem radius_transfer (a b j H R : ℤ)
    (hj : 1 ≤ j) (hH : j ≤ H) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |(2-j)*a+(j-1)*b| ≤ 3*H*R := by
  have h₁ : |2-j| ≤ H := by rw [abs_le]; constructor <;> omega
  have h₂ : |j-1| ≤ H := by rw [abs_le]; constructor <;> omega
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hp : 0 ≤ H := by omega
  have hR := (abs_nonneg a).trans ha
  linarith [mul_le_mul h₁ ha (abs_nonneg _) hp, mul_le_mul h₂ hb (abs_nonneg _) hp,
    mul_nonneg hp hR]
end
end E257.SmallRadix

/- DigitBox257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R T r : ℕ} {B : ℤ}

abbrev Digit (ι : Type*) := ℤ × (ι → ℤ)
def cube (ι : Type*) [Fintype ι] (m : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(m:ℤ)) m
def choices (ι : Type*) [Fintype ι] (m T : ℕ) : Finset (Digit ι) :=
  Icc (1:ℤ) T ×ˢ cube ι m
def dot (g v : ι → ℤ) := ∑ i, g i * v i
def z (B : ℤ) (g : ι → ℤ) (p : Digit ι) := B*p.1 + dot g p.2
def error (v : ι → ℤ) (R : ℕ) := ∀ i, |v i| ≤ (R:ℤ)
def inner (m R : ℕ) (v : ι → ℤ) :=
  (cube ι (m-R)).image fun u => (fun i => u i - v i)
def discard (r m R : ℕ) (v : ι → ℤ) :=
  Icc (1:ℤ) r ×ˢ inner m R v

theorem cube_iff {v : ι → ℤ} : v ∈ cube ι m ↔ error v m := by
  simp only [cube,Fintype.mem_piFinset,mem_Icc,error,abs_le]

theorem cube_card (ι : Type*) [Fintype ι] (m : ℕ) :
    (cube ι m).card = (2*m+1)^Fintype.card ι := by
  have he : ((m:ℤ)+1 - -↑m).toNat = 2*m+1 := by omega
  simp only [cube,Fintype.card_piFinset,Int.card_Icc,he,prod_const,card_univ]

theorem choices_card (ι : Type*) [Fintype ι] (m T : ℕ) :
    (choices ι m T).card = T*(2*m+1)^Fintype.card ι := by
  rw [choices,card_product,Int.card_Icc,cube_card]
  rw [show ((T:ℤ)+1-1).toNat = T by omega]

theorem discard_card (m R r : ℕ) (v : ι → ℤ) :
    (discard r m R v).card = r*(2*(m-R)+1)^Fintype.card ι := by
  have hi : Function.Injective (fun u : ι → ℤ => (fun i => u i - v i)) := by
    intro u w he
    funext i
    exact sub_left_inj.mp (congrFun he i)
  rw [discard,card_product,inner,card_image_of_injective _ hi,Int.card_Icc,cube_card,
    show ((r:ℤ)+1-1).toNat = r by omega]

theorem loss (u v d : ℕ) (hu : u ≤ v) :
    v^(d+1) ≤ v*u^d + d*(v-u)*v^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : v = u+(v-u) := (Nat.add_sub_of_le hu).symm
    calc
      _ ≤ (v*u^d + d*(v-u)*v^d)*v := by rw [pow_succ v (d+1)]; exact Nat.mul_le_mul_right _ ih
      _ = v*u^(d+1) + d*(v-u)*v^(d+1) + (v-u)*v*u^d := by
        calc
          _ = v*u^d*(u+(v-u)) + d*(v-u)*v^(d+1) := by rw [← he]; ring
          _ = _ := by ring
      _ ≤ v*u^(d+1) + d*(v-u)*v^(d+1) + (v-u)*v*v^d :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)) _
      _ = _ := by ring

theorem overlap (m R d : ℕ) (hm : 4*(d+1)*R ≤ m) :
    3*(2*m+1)^d ≤ 4*(2*(m-R)+1)^d := by
  have hr : R ≤ m := by nlinarith
  let v := 2*m+1
  let u := 2*(m-R)+1
  have h1 : u ≤ v := by unfold u v; omega
  have h2 : v-u = 2*R := by unfold u v; omega
  have h3 : 4*d*(v-u) ≤ v := by rw [h2]; unfold v; nlinarith
  have h := loss u v d h1
  rw [pow_succ] at h
  change 3*v^d ≤ 4*u^d
  apply le_of_mul_le_mul_left _ (show 0 < v by unfold v; omega)
  linarith [Nat.mul_le_mul_right (v^d) h3]

theorem discard_sub {v : ι → ℤ} (hv : error v R) (hr : R ≤ m) (ht : r ≤ T) :
    discard r m R v ⊆ choices ι m T := by
  rintro ⟨x,q⟩ h
  obtain ⟨hx,hq⟩ := mem_product.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hh⟩ := mem_Icc.mp hx
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨hl,hh.trans (by exact_mod_cast ht)⟩,cube_iff.mpr ?_⟩
  intro i
  have h1 := cube_iff.mp hu i
  have h2 := hv i
  simp only [abs_le] at h1 h2 ⊢
  omega
end
end E257.Box

/- PairDigit257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R T r : ℕ} {B h : ℤ}

def project (K : ℕ) (B h : ℤ) (g : ι → ℤ) (p : Digit ι) :=
  Stage.digit K B h (z B g p)

theorem reflected (g v : ι → ℤ) (hv : error v R) (hr : R ≤ m)
    (ht : 2*r ≤ T) (he : r+j = K+1) (hh : h = j*B + dot g v)
    (p : Digit ι) (hp : p ∈ discard r m R v) :
    ∃ p' ∈ choices ι m T \ discard r m R v, project K B h g p' = project K B h g p := by
  obtain ⟨x,q⟩ := p
  obtain ⟨hx,hq⟩ := mem_product.mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  obtain ⟨hl,hh'⟩ := mem_Icc.mp hx
  let y := 2*(K:ℤ)+3-2*j-x
  let w (i : ι) := -u i-v i
  change (1:ℤ) ≤ x at hl
  change x ≤ (r:ℤ) at hh'
  have hy : (r:ℤ) < y ∧ y ≤ T := by unfold y; omega
  have hw : w ∈ cube ι m := by
    apply cube_iff.mpr
    intro i
    have h1 := cube_iff.mp hu i
    have h2 := hv i
    unfold w
    simp only [abs_le] at h1 h2 ⊢
    omega
  refine ⟨(y,w),mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hy.2⟩,hw⟩,
    fun h => hy.1.not_ge (mem_Icc.mp (mem_product.mp h).1).2⟩,?_⟩
  have hw' : dot g w = -2*dot g v-dot g (fun i => u i-v i) := by
    unfold dot w
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  subst h
  unfold project z
  simp only [hw']
  exact (Stage.reflection K B j (dot g v) x (dot g (fun i => u i-v i))).symm

theorem digit_compression (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (ht : 2*r ≤ T) (ht' : T ≤ 4*r)
    (he : r+j = K+1) (hh : h = j*B + dot g v) :
    16 * ((choices ι m T).image (project K B h g)).card ≤ 13*(choices ι m T).card := by
  have hr : R ≤ m := by nlinarith
  let C := choices ι m T
  let D := discard r m R v
  let f := project K B h g
  have hs : C.image f ⊆ (C \ D).image f := by
    apply image_subset_iff.mpr
    intro p hp
    by_cases hd : p ∈ D
    · exact mem_image.mpr (reflected g v hv hr ht he hh p hd)
    · exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,hd⟩,rfl⟩
  have hd : D ⊆ C := discard_sub hv hr (by omega)
  have hsz := (card_le_card hs).trans card_image_le
  rw [card_sdiff_of_subset hd] at hsz
  have hc : 3*C.card ≤ 16*D.card := by
    unfold C D
    rw [choices_card,discard_card]
    calc
      _ = T * (3 * (2*m+1)^Fintype.card ι) := by ring
      _ ≤ (4*r) * (4*(2*(m-R)+1)^Fintype.card ι) :=
        Nat.mul_le_mul ht' (overlap m R _ hm)
      _ = _ := by ring
  change 16*(C.image f).card ≤ 13*C.card
  omega
end
end E257.Box

/- Places257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R r : ℕ} {B h : ℤ}

def copies (K : ℕ) := 100 * Nat.clog 2 (K+1)
def levels (K : ℕ) := Nat.clog 2 (2*K+1)
abbrev Place (K : ℕ) := Fin (copies K) × Fin (levels K)
def places (K : ℕ) := copies K * levels K
def height (i : Fin (levels K)) := 2^(i.val+1)
def strings (ι : Type*) [Fintype ι] (K m : ℕ) : Finset (Place K → Digit ι) :=
  Fintype.piFinset fun p => choices ι m (height p.2)

theorem mem_strings {s : Place K → Digit ι} :
    s ∈ strings ι K m ↔ ∀ i : Place K, s i ∈ choices ι m (height i.2) :=
  Fintype.mem_piFinset

theorem count_places (K : ℕ) : Fintype.card (Place K) = places K := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; rfl

theorem height_bounds (i : Fin (levels K)) :
    2 ≤ height i ∧ height i ≤ 4*K+2 := by
  have h1 : 0 < levels K := Nat.zero_lt_of_lt i.isLt
  have hk : 1 < 2*K+1 := by
    by_contra! h
    rw [levels,Nat.clog_of_right_le_one h] at h1; omega
  have h := Nat.pow_pred_clog_lt_self 2 hk
  unfold height
  refine ⟨Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ i.val+1 by omega),?_⟩
  have hi : i.val ≤ (levels K).pred := by rw [Nat.pred_eq_sub_one]; omega
  have h2 := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi).trans h.le
  rw [pow_succ]; omega

theorem matching (hr : 0 < r) (hr' : r ≤ K) :
    ∃ i : Fin (levels K), 2*r ≤ height i ∧ height i ≤ 4*r := by
  have hr1 : 1 < 2*r+1 := by omega
  have hi := Nat.clog_pos (by decide : 1 < (2:ℕ)) hr1
  have hi' : Nat.clog 2 (2*r+1) ≤ levels K := Nat.clog_mono_right _ (by omega)
  refine ⟨⟨(Nat.clog 2 (2*r+1)).pred,by rw [Nat.pred_eq_sub_one]; omega⟩,?_⟩
  have h1 := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (2*r+1)
  have h2 := Nat.pow_pred_clog_lt_self 2 hr1
  unfold height
  dsimp only
  constructor
  · rw [Nat.pred_eq_sub_one,Nat.sub_add_cancel hi]
    omega
  · rw [pow_succ]; omega

theorem strings_count (ι : Type*) [Fintype ι] (K m : ℕ) :
    2^places K ≤ (strings ι K m).card ∧
    (strings ι K m).card ≤ ((4*K+2)*(2*m+1)^Fintype.card ι)^places K := by
  rw [strings,Fintype.card_piFinset,← count_places,← card_univ,← prod_const,← prod_const]
  constructor
  · apply Finset.prod_le_prod
    intro i _
    rw [choices_card]
    exact (height_bounds i.2).1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · apply Finset.prod_le_prod
    intro i _
    rw [choices_card]
    exact Nat.mul_le_mul_right _ (height_bounds i.2).2

theorem saving (K : ℕ) : (K+1)^8 * 13^copies K ≤ 16^copies K := by
  have h1 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (K+1)) 8
  rw [← pow_mul,mul_comm (Nat.clog _ _),pow_mul] at h1
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [copies,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) _

theorem prod_scale (i : Fin (levels K)) (a : ℕ) :
    (∏ p : Place K, if p.2 = i then a else 1) = a^copies K := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_ite_eq' i (fun _ => a),prod_const,card_univ,Fintype.card_fin]
end
end E257.Box

/- Compress257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R : ℕ} {B h : ℤ}

def outputs (K m : ℕ) (B h : ℤ) (g : ι → ℤ) : Finset (Place K → ℤ) :=
  Fintype.piFinset fun p => (choices ι m (height p.2)).image (project K B h g)

theorem outputs_count (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hh : h = j*B + dot g v) :
    (K+1)^8 * (outputs K m B h g).card ≤ (strings ι K m).card := by
  let r := K+1-j
  have he : r+j = K+1 := by unfold r; omega
  obtain ⟨i,ht,ht'⟩ := matching (show 0 < r by omega) (show r ≤ K by omega)
  let C (p : Place K) := choices ι m (height p.2)
  let f := project K B h g
  have h1 (p : Place K) (_ : p ∈ univ) :
      (if p.2 = i then 16 else 1)*((C p).image f).card ≤
      (if p.2 = i then 13 else 1)*(C p).card := by
    split
    · rename_i hpi
      unfold C
      rw [hpi]
      exact digit_compression g v hv hm ht ht' he hh
    · simpa only [one_mul] using
        Nat.mul_le_mul_left 1 (card_image_le (s:=C p) (f:=f))
  have h2 := Finset.prod_le_prod h1
  rw [prod_mul_distrib,prod_mul_distrib,prod_scale,prod_scale] at h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 13^copies K by positivity)
  rw [outputs,strings,Fintype.card_piFinset,Fintype.card_piFinset,← mul_assoc,mul_comm
    (13^copies K) ((K+1)^8)]
  exact (Nat.mul_le_mul_right _ (saving K)).trans h2

/-- Compression is stable under arbitrary further processing of the projected digits. -/
theorem early {α : Type*} [DecidableEq α] (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hh : h = j*B + dot g v)
    (f : (Place K → Digit ι) → α) (F : (Place K → ℤ) → α)
    (hf : ∀ s ∈ strings ι K m, f s = F (fun p => project K B h g (s p))) :
    (K+1)^8 * ((strings ι K m).image f).card ≤ (strings ι K m).card := by
  have hs : (strings ι K m).image f ⊆ (outputs K m B h g).image F := by
    apply image_subset_iff.mpr
    intro s hs
    exact mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr
      (fun p => mem_image_of_mem _ (mem_strings.mp hs p)),(hf s hs).symm⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le)).trans
    (outputs_count g v hv hm hj hj' hh)
end
end E257.Box

/- RadixGap257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section

variable {ι σ : Type*} [Fintype ι] [Fintype σ] {Q r Λ D : ℤ}

theorem radix_fin (hq : 1 < Q) (_hr : 0 < r) (n : ℕ) (c : Fin n → ℤ)
    (hc : ∀ i, |c i| ≤ (Q-1)*r)
    (hc' : ∀ i, c i ≠ 0 → r ≤ |c i|) :
    let v := ∑ i, Q^i.val*c i
    |v| ≤ (Q^n-1)*r ∧ ((∃ i, c i ≠ 0) → r ≤ |v|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    let f (i : Fin n) := c i.castSucc
    let v := ∑ i, Q^i.val*f i
    let a := c (Fin.last n)
    obtain ⟨h₁,h₂⟩ := ih f (fun i => hc i.castSucc) (fun i => hc' i.castSucc)
    have hq' : 0 < Q := by omega
    change |v+Q^n*a| ≤ _ ∧ (_ → r ≤ |v+Q^n*a|)
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (by positivity : 0 < Q^n),pow_succ]
      have hu : Q^n*|a| ≤ Q^n*((Q-1)*r) :=
        mul_le_mul_of_nonneg_left (hc _) (by positivity)
      change |v| ≤ _ at h₁
      linarith
    · intro hex
      by_cases ha : a = 0
      · rw [ha,mul_zero,add_zero]
        apply h₂
        obtain ⟨i,hi⟩ := hex
        refine Fin.lastCases (motive:=fun i => c i ≠ 0 → ∃ k, f k ≠ 0)
          (fun h => (h ha).elim) (fun k hk => ⟨k,hk⟩) i hi
      · rw [add_comm]
        refine le_trans ?_ (abs_sub_abs_le_abs_add _ _)
        rw [abs_mul,abs_of_pos (by positivity : 0 < Q^n)]
        have hl : Q^n*r ≤ Q^n*|a| := mul_le_mul_of_nonneg_left (hc' _ ha) (by positivity)
        change |v| ≤ _ at h₁
        linarith

def pos (i : σ) := (Fintype.equivFin σ i).val

theorem radix (hq : 1 < Q) (hr : 0 < r) (c : σ → ℤ)
    (hc : ∀ i, |c i| ≤ (Q-1)*r)
    (hc' : ∀ i, c i ≠ 0 → r ≤ |c i|) :
    let v := ∑ i, Q^(pos i)*c i
    |v| ≤ Q^(Fintype.card σ)*r ∧ ((∃ i, c i ≠ 0) → r ≤ |v|) := by
  let e := Fintype.equivFin σ
  let f i := c (e.symm i)
  have he : ∑ i, Q^(pos i)*c i = ∑ i, Q^i.val*f i :=
    Fintype.sum_equiv e _ _ fun i => by simp [pos,f,e]
  dsimp only
  rw [he]
  obtain ⟨h₁,h₂⟩ := radix_fin hq hr _ f (fun i => hc _) (fun i => hc' _)
  refine ⟨by linarith,?_⟩
  rintro ⟨i,hi⟩
  exact h₂ ⟨e i,by simpa [f] using hi⟩

structure Spread (g : ι → ℤ) (Λ : ℤ) : Prop where
  pos : ∀ i, 0 < g i
  gap : ∀ i j, i ≠ j → g i ≤ g j → Λ*g i ≤ g j

theorem Spread.nonzero {g : ι → ℤ} (h : Spread g Λ) (c : ι → ℤ)
    (hD : 0 < D) (hr : 0 < r) (hΛ : Fintype.card ι * D < Λ)
    (hc : ∀ i, |c i| ≤ D*r) (hl : ∀ i, c i ≠ 0 → r ≤ |c i|)
    (hs : ∃ i, c i ≠ 0) : ∑ i, g i*c i ≠ 0 := by
  let S := univ.filter (fun i => c i ≠ 0)
  obtain ⟨k,hk,hmax⟩ := exists_max_image S g (by
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  have hk' := h.pos k
  have h0 : 0 < Λ := lt_of_le_of_lt (by positivity) hΛ
  let E := univ.erase k
  have hb : Λ * |∑ i ∈ E, g i*c i| < Λ * (g k*r) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h0.le) ?_
    rw [mul_sum]
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (g k*(D*r)) ?_) ?_
    · intro i hi
      by_cases he : c i = 0
      · rw [he,mul_zero,abs_zero,mul_zero]
        positivity
      rw [abs_mul,abs_of_pos (h.pos i),← mul_assoc]
      exact mul_le_mul (h.gap i k (mem_erase.mp hi).1
        (hmax i (mem_filter.mpr ⟨mem_univ _,he⟩))) (hc i) (abs_nonneg _) hk'.le
    · rw [nsmul_eq_mul]
      have he : (E.card:ℤ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ _
      have hh := (mul_le_mul_of_nonneg_right he hD.le).trans_lt hΛ
      linarith [mul_lt_mul_of_pos_right hh (by positivity : 0 < g k*r)]
  have ha := lt_of_mul_lt_mul_left hb h0.le
  have hh := hl k (mem_filter.mp hk).2
  rw [← sum_erase_add _ _ (mem_univ k)]
  intro hz
  have h1 : (∑ i ∈ E, g i*c i) = -(g k*c k) := eq_neg_of_add_eq_zero_left hz
  rw [h1,abs_neg,abs_mul,abs_of_pos hk'] at ha
  exact ha.not_ge (mul_le_mul_of_nonneg_left hh hk'.le)
end
end E257.Box

/- Weighted257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι σ : Type*} [Fintype ι] [Fintype σ] {Q r Λ D M B : ℤ} {g : ι → ℤ}

theorem weighted (h : Spread g Λ) (hq : 1 < Q)
    (hΛ : Fintype.card ι * Q^Fintype.card σ < Λ) (hr : 0 < r)
    (x : σ → ι → ℤ) (hx : ∃ p i, x p i ≠ 0) (hd : ∀ p i, |x p i| ≤ D)
    (w : σ → ℤ) (hw : ∀ p, r ≤ w p ∧ w p ≤ M*r) (hm : D*M ≤ Q-1) :
    ∑ p, Q^pos p * (dot g (x p)*w p) ≠ 0 := by
  let c (i : ι) (p : σ) := x p i*w p
  let v (i : ι) := ∑ p, Q^pos p * c i p
  have hq' : 0 < Q := by omega
  have h1 (i : ι) : |v i| ≤ Q^Fintype.card σ*r ∧
      ((∃ p, c i p ≠ 0) → r ≤ |v i|) := by
    apply radix hq hr
    · intro p
      have hp := (hw p).1
      rw [show c i p = x p i*w p from rfl,abs_mul,abs_of_pos (hr.trans_le hp)]
      calc
        _ ≤ D*(M*r) := mul_le_mul (hd p i) (hw p).2 (by omega) ((abs_nonneg _).trans (hd p i))
        _ ≤ (Q-1)*r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hm hr.le
    · intro p hp
      have hp' := left_ne_zero_of_mul hp
      change x p i ≠ 0 at hp'
      unfold c
      rw [abs_mul,abs_of_pos (hr.trans_le (hw p).1)]
      exact (hw p).1.trans (le_mul_of_one_le_left (hr.trans_le (hw p).1).le (Int.one_le_abs hp'))
  have he : ∑ p, Q^pos p * (dot g (x p)*w p) = ∑ i, g i*v i := by
    unfold dot v c
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
  rw [he]
  apply h.nonzero v (by positivity) hr hΛ (fun i => (h1 i).1)
  · intro i hi
    apply (h1 i).2
    by_contra! hn
    exact hi (sum_eq_zero fun p _ => by rw [hn p,mul_zero])
  · obtain ⟨p,i,hx⟩ := hx
    have h2 := (h1 i).2 ⟨p,mul_ne_zero hx (hr.trans_le (hw p).1).ne'⟩
    exact ⟨i,abs_pos.mp (hr.trans_le h2)⟩

def extra (B : ℤ) (g : ι → ℤ) : Option ι → ℤ
  | none => B
  | some i => g i

def coeff (d : Digit ι) := extra d.1 d.2

theorem eval_difference (B : ℤ) (g : ι → ℤ) (x y : Digit ι) :
    dot (extra B g) (fun i => coeff x i - coeff y i) = z B g x - z B g y := by
  rw [dot,Fintype.sum_option]
  simp only [coeff,extra,z,dot,mul_sub,sum_sub_distrib]
  ring

theorem diff_ne {s t : σ → Digit ι} (hne : s ≠ t) :
    ∃ p i, coeff (s p) i - coeff (t p) i ≠ 0 := by
  by_contra! hx
  apply hne
  funext p
  exact Prod.ext (sub_eq_zero.mp (hx p none)) (funext fun i => sub_eq_zero.mp (hx p (some i)))

structure Basis (g : ι → ℤ) (B Λ : ℤ)  : Prop extends Spread (extra B g) Λ where
  lower : ∀ i, Λ * g i ≤ B

omit [Fintype ι] in
theorem Basis.low (h : Basis g B Λ) (i : ι) : 0 < g i := h.pos (some i)
omit [Fintype ι] in
theorem Basis.high (h : Basis g B Λ) : 0 < B := h.pos none

theorem Basis.tiny (h : Basis g B Λ) (hl : 0 < Λ) {m : ℕ} (v : ι → ℤ)
    (hv : error v m) (hs : 8*Fintype.card ι*(m:ℤ) ≤ Λ) :
    8*|dot g v| ≤ B := by
  have hb := h.high
  apply le_of_mul_le_mul_left _ hl
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hl.le) (by norm_num)) ?_
  rw [mul_sum]
  have hu : ∑ i, Λ * |g i*v i| ≤ ∑ _i : ι, B * (m:ℤ) := by
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_pos (h.low i),← mul_assoc]
    exact mul_le_mul (h.lower i) (hv i) (abs_nonneg _) hb.le
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  linarith [mul_le_mul_of_nonneg_right hs hb.le]
end
end E257.Box

/- DigitStage257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R : ℕ} {B Λ h : ℤ} {g : ι → ℤ}

abbrev StringAt (ι : Type*) (K : ℕ) := Place K → Digit ι
def Q (K m : ℕ) := 1000*(K+1)^2*(m+1)
def U (K m : ℕ) (B : ℤ) (g : ι → ℤ) (s : StringAt ι K) :=
  2*∑ p, (Q K m:ℤ)^pos p*z B g (s p)
def V (K m : ℕ) (B : ℤ) (g : ι → ℤ) (s : StringAt ι K) :=
  ∑ p, (Q K m:ℤ)^pos p*((2*(K:ℤ)+3)*B*z B g (s p)-z B g (s p)^2)
def proj (K m : ℕ) (B h : ℤ) (g : ι → ℤ) (s : StringAt ι K) :=
  h*U K m B g s - V K m B g s

theorem proj_eq (K m : ℕ) (B h : ℤ) (g : ι → ℤ) (s : StringAt ι K) :
    proj K m B h g s = ∑ p, (Q K m:ℤ)^pos p * project K B h g (s p) := by
  unfold proj U V project Stage.digit
  rw [← mul_assoc,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem early_bound (g v : ι → ℤ) (hv : error v R)
    (hm : 4*(Fintype.card ι+1)*R ≤ m) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hh : h = j*B + dot g v) (α Δ : ℤ) :
    (K+1)^8 * ((strings ι K m).image
      (fun s => α*h + Δ*proj K m B h g s)).card ≤ (strings ι K m).card := by
  refine early g v hv hm hj hj' hh _
    (fun u => α*h + Δ*∑ p, (Q K m:ℤ)^pos p * u p) ?_
  intro s _
  rw [proj_eq]

theorem Q_lb (K m : ℕ) : 1 < (Q K m:ℤ) ∧
    4*((K:ℤ)+1)*(m+1)*(32*(K+1)) ≤ (Q K m:ℤ)-1 := by
  unfold Q
  push_cast
  have h1 : 1 ≤ ((K:ℤ)+1)^2*(m+1) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by omega)) (by omega)
  constructor <;> linarith

theorem digits {s : StringAt ι K} (hs : s ∈ strings ι K m) (p : Place K) :
    1 ≤ (s p).1 ∧ (s p).1 ≤ 4*(K:ℤ)+2 ∧ error (s p).2 m := by
  obtain ⟨hx,hv⟩ := mem_product.mp (mem_strings.mp hs p)
  obtain ⟨h1,h2⟩ := mem_Icc.mp hx
  exact ⟨h1,h2.trans (by exact_mod_cast (height_bounds p.2).2),cube_iff.mp hv⟩

theorem digits_diff {s t : StringAt ι K} (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m)
    (p : Place K) (i : Option ι) :
    |coeff (s p) i - coeff (t p) i| ≤ 4*((K:ℤ)+1)*(m+1) := by
  obtain ⟨hs1,hs2,hs3⟩ := digits hs p
  obtain ⟨ht1,ht2,ht3⟩ := digits ht p
  cases i with
  | none =>
    change |(s p).1-(t p).1| ≤ _
    rw [abs_le]
    constructor <;> nlinarith
  | some i =>
    change |(s p).2 i-(t p).2 i| ≤ _
    have h1 := abs_le.mp (hs3 i)
    have h2 := abs_le.mp (ht3 i)
    rw [abs_le]
    constructor <;> nlinarith

def Gap (ι : Type*) [Fintype ι] (K m : ℕ) (Λ : ℤ) :=
  ((Fintype.card ι:ℤ)+1)*(Q K m:ℤ)^places K < Λ ∧ 8*Fintype.card ι*(m:ℤ) ≤ Λ

theorem compare_strings (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    {s t : StringAt ι K} (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m) (hne : s ≠ t)
    (w : Place K → ℤ) {r : ℤ} (hr : 0 < r)
    (hw : ∀ p, r ≤ w p ∧ w p ≤ 32*((K:ℤ)+1)*r) :
    ∑ p, (Q K m:ℤ)^pos p * ((z B g (s p)-z B g (t p))*w p) ≠ 0 := by
  have h := weighted hb.toSpread (Q_lb K m).1 (by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,count_places]
    exact hgap.1) hr _ (diff_ne hne) (digits_diff hs ht) w hw (Q_lb K m).2
  simp_rw [eval_difference] at h
  exact h

theorem distinct_U (hb : Basis g B Λ) (hgap : Gap ι K m Λ) :
    Set.InjOn (U K m B g) (strings ι K m) := by
  intro s hs t ht he
  by_contra hne
  have h := compare_strings hb hgap hs ht hne (fun _ => 1) (r:=1) (by decide)
    (by intro p; constructor <;> omega)
  simp only [mul_one,mul_sub,sum_sub_distrib] at h
  unfold U at he
  exact h (by linarith)
end
end E257.Box

/- Retained257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {K j m R : ℕ} {B Λ h : ℤ} {g : ι → ℤ}

def multiplier (K : ℕ) (B h x y : ℤ) :=
  2*(2*h-(2*(K:ℤ)+3)*B+x+y)

theorem retained_weights (hk : 1 ≤ K) (hj : K+1 ≤ j)
    (hb : Basis g B Λ) (hgap : Gap ι K m Λ) (hh : 8*|h-j*B| ≤ B)
    {s t : StringAt ι K} (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m)
    (p : Place K) :
    let r := (2*((j:ℤ)-(K+1))+1)*B
    let w := multiplier K B h (z B g (s p)) (z B g (t p))
    r ≤ w ∧ w ≤ 32*((K:ℤ)+1)*r := by
  obtain ⟨hs1,hs2,hs3⟩ := digits hs p
  obtain ⟨ht1,ht2,ht3⟩ := digits ht p
  have hl : 0 < Λ := lt_of_le_of_lt (by positivity) hgap.1
  have h1 := hb.tiny hl _ hs3 hgap.2
  have h2 := hb.tiny hl _ ht3 hgap.2
  have hb' := hb.high
  have h3 := SmallRadix.weight (K:=(K:ℤ)) (j:=(j:ℤ)) (by omega) (by omega)
    hs1 ht1 hs2 ht2
  have h4 := mul_le_mul_of_nonneg_right h3.1 hb'.le
  have h5 := mul_le_mul_of_nonneg_right h3.2 hb'.le
  have h6 : B ≤ (2*((j:ℤ)-(K+1))+1)*B :=
    le_mul_of_one_le_left hb'.le (by omega)
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (K:ℤ)+1 by omega)
  have h8 : B ≤ ((K:ℤ)+1)*B := le_mul_of_one_le_left hb'.le (by omega)
  have h9 := abs_le.mp (show |h-j*B| ≤ |h-j*B| from le_rfl)
  have h10 := abs_le.mp (show |dot g (s p).2| ≤ |dot g (s p).2| from le_rfl)
  have h11 := abs_le.mp (show |dot g (t p).2| ≤ |dot g (t p).2| from le_rfl)
  dsimp only [multiplier,z]
  constructor <;> linarith

theorem retained (hk : 1 ≤ K) (hj : K+1 ≤ j)
    (hb : Basis g B Λ) (hgap : Gap ι K m Λ) (hh : 8*|h-j*B| ≤ B) :
    Set.InjOn (proj K m B h g) (strings ι K m) := by
  intro s hs t ht he
  by_contra hne
  let w := fun p => multiplier K B h (z B g (s p)) (z B g (t p))
  have hr : 0 < (2*((j:ℤ)-(K+1))+1)*B := mul_pos (by omega) hb.high
  apply compare_strings hb hgap hs ht hne w hr (retained_weights hk hj hb hgap hh hs ht)
  have h1 : 2*(proj K m B h g s - proj K m B h g t) = 0 := by rw [he,sub_self,mul_zero]
  rw [proj_eq,proj_eq,← sum_sub_distrib,mul_sum] at h1
  refine Eq.trans ?_ h1
  apply sum_congr rfl
  intro p _
  dsimp only [w,multiplier,project,Stage.digit]
  ring

theorem retained_output (hk : 1 ≤ K) (hj : K+1 ≤ j)
    (hb : Basis g B Λ) (hgap : Gap ι K m Λ) (hh : 8*|h-j*B| ≤ B)
    (α : ℤ) {Δ : ℤ} (hΔ : Δ ≠ 0) :
    Set.InjOn (fun s => α*h + Δ*proj K m B h g s) (strings ι K m) := by
  intro s hs t ht he
  exact retained hk hj hb hgap hh hs ht (mul_left_cancel₀ hΔ (add_left_cancel he))
end
end E257.Box
