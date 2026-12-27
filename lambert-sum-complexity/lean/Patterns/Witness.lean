module

public import Mathlib.Combinatorics.Pigeonhole
public import Patterns.Sifting

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- BadEvents257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical

def clean (B : Finset ℕ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∉ B

def rough (z : ℝ) (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → z < p

variable {S B : Finset ℕ} {a W N j : ℕ} {err Y T z : ℝ}

theorem sum_event {ι : Type*} {I : Finset ι} (f : ι → Finset ℕ) (w : ι → ℝ)
    (h : ∀ i ∈ I, ((f i).card:ℝ) ≤ w i * S.card) :
    ((I.biUnion f).card : ℝ) ≤ (∑ i ∈ I, w i) * S.card := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s:=I) (t:=f))

theorem square_sum (t M : ℕ) (ht : 0 < t) :
    ∑ i ∈ Ico t (t+M), (8:ℝ) / ((i:ℝ)+1)^2 ≤ (8:ℝ)/t := by
  let g (i : ℕ) : ℝ := -(8/(i:ℝ))
  have he := sum_Ico_sub g (Nat.le_add_right t M)
  refine le_trans (b:=∑ i ∈ Ico t (t+M), (g (i+1)-g i)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hp : (0:ℝ) < i := by exact_mod_cast ht.trans_le (mem_Ico.mp hi).1
    unfold g
    push_cast
    field_simp
    linarith
  · rw [he]
    unfold g
    linarith [show 0 ≤ 8 / (↑(t+M):ℝ) by positivity]

theorem nonsquare (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hs : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2)
    (hy : 0 ≤ Y) (hz : 1 ≤ z) (hr : ∀ x ∈ S, rough z (quotient a W x)) :
    ((S.filter fun x => ¬ Squarefree (quotient a W x)).card:ℝ) ≤
      (16/z + Y*err)*S.card := by
  let t := ⌊z⌋₊
  let M := ⌊Y⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr hz
  let I := Ico t (t+M)
  let f := fun i : ℕ => S.filter fun x => Nat.Prime (i+1) ∧ (i+1)^2 ∣ quotient a W x
  have hsub : (S.filter fun x => ¬ Squarefree (quotient a W x)) ⊆ I.biUnion f := by
    intro x hx
    obtain ⟨hx',hb⟩ := mem_filter.mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hb
    push Not at hb
    obtain ⟨p,hp,hp2⟩ := hb
    have hp' := hp
    have hp1 := hr x hx' p hp' ((dvd_mul_right _ _).trans hp2)
    have hp3 : t < p := by exact_mod_cast (Nat.floor_le (zero_le_one.trans hz)).trans_lt hp1
    have hp4 : p ≤ M := by
      have hlt : (p:ℝ)^2 ≤ Y^2 := le_trans (by
        rw [sq];exact_mod_cast Nat.le_of_dvd (hs x hx').1 hp2) (hs x hx').2
      exact Nat.le_floor (by nlinarith)
    apply mem_biUnion.mpr
    refine ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hx',?_⟩⟩
    rw [Nat.sub_add_cancel hp'.pos,sq]; exact ⟨hp',hp2⟩
  let w (i : ℕ) := 8/((i:ℝ)+1)^2+err
  have hf : ∀ i ∈ I, ((f i).card:ℝ) ≤ w i * S.card := by
    intro i _
    by_cases hp : Nat.Prime (i+1)
    · have hv := h.dvd he hw a (m:=(i+1)^2) (by positivity)
      unfold w f
      simpa [hp,Nat.primeFactors_prime_pow (show (2:ℕ) ≠ 0 by decide) hp,
        show (4:ℝ)*2=8 by norm_num] using hv
    · simp [f,hp]
      unfold w; positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((sum_event f w hf).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : z ≤ 2*(t:ℝ) := by
    have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have h3 : z < (t:ℝ)+1 := Nat.lt_floor_add_one z
    linarith
  have h2 : (8:ℝ)/t ≤ 16/z := by
    rw [div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hz)]
    linarith
  unfold w I
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
  exact add_le_add ((square_sum t M ht).trans h2) (mul_le_mul_of_nonneg_right (Nat.floor_le hy) he)

theorem banned_event (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hz : 0 < z) (hr : ∀ x ∈ S, rough z (quotient a W x)) (B : Finset ℕ) :
    ((S.filter fun x => ∃ p ∈ B, Nat.Prime p ∧ p ∣ quotient a W x).card:ℝ)
      ≤ (B.card * (8/z+err))*S.card := by
  let f (p : ℕ) := S.filter fun x => p.Prime ∧ p ∣ quotient a W x
  have hsub : (S.filter fun x => ∃ p ∈ B, Nat.Prime p ∧ p ∣ quotient a W x) ⊆ B.biUnion f := by
    intro x hx
    obtain ⟨hx',p,hp,h1,h2⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx',h1,h2⟩⟩
  have hf : ∀ p ∈ B, ((f p).card:ℝ) ≤ (8/z+err) * S.card := by
    intro p _
    by_cases hn : (f p).Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨hx',hp,hp'⟩ := mem_filter.mp hx
      have hz' := hr x hx' p hp hp'
      have hv := h.dvd he hw a hp.pos
      rw [hp.primeFactors,card_singleton,pow_one,show (4:ℝ)*2=8 by norm_num] at hv
      simp only [f,hp,true_and]
      exact hv.trans (mul_le_mul_of_nonneg_right (add_le_add_left
        (div_le_div_of_nonneg_left (by norm_num) hz hz'.le) _) (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_event (I:=B) f (fun _ => 8/z+err) hf

def badCost (B : Finset ℕ) (z Y err : ℝ) := 16/z + Y*err + B.card*(8/z+err)

theorem bad_count (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hs : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2)
    (hy : 0 ≤ Y) (hz : 1 ≤ z) (hr : ∀ x ∈ S, rough z (quotient a W x)) (B : Finset ℕ) :
    ((S.filter fun x => ¬ clean B (quotient a W x)).card:ℝ) ≤ badCost B z Y err * S.card := by
  have hn := nonsquare h he hw hs hy hz hr
  have hb := banned_event h he hw (zero_lt_one.trans_le hz) hr B
  unfold badCost
  rw [add_mul]
  refine le_trans ?_ (add_le_add hn hb)
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx',hbad⟩ := mem_filter.mp hx
  by_cases hq : Squarefree (quotient a W x)
  · apply mem_union_right
    refine mem_filter.mpr ⟨hx',?_⟩
    by_contra hnone
    exact hbad ⟨hq,fun p hp hd hpb => hnone ⟨p,hpb,hp,hd⟩⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hx',hq⟩)
end
end E257.Sieve

/- GoodOffsets257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical
variable {S B : Finset ℕ} {a W N n j R : ℕ} {T z err : ℝ} {A : Fin N → ℕ → ℕ}

theorem Column.rough_at (hc : Column S T N n W A) (ht : 1 < T)
    (hn : 0 < N) (hw : 0 < W) (hr : R ≤ depth T)
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*N*R → p ∣ W)
    (i : Fin N) (hj : 0 < j) (hj' : j ≤ R) {x : ℕ} (hx : x ∈ S)
    (hq : Nat.Coprime (quotient (A i j) W x) W) :
    rough (Z T N (depth T) R) (quotient (A i j) W x) := by
  intro p hp hd
  have hpW := hp.coprime_iff_not_dvd.mp (hq.of_dvd_left hd)
  have hl : 2*N*j < p := lt_of_not_ge fun h => hpW
    (hs p hp (h.trans (Nat.mul_le_mul_left _ hj')))
  by_contra! hf
  have hle := hf.trans (Z_anti (zero_lt_one.trans ht) hn (depth_pos ht) hj hj')
  exact hpW (((hc.excludes i j hj (hj'.trans hr)).allow hw hx hp hd hl hle).trans
    (Nat.gcd_dvd_right _ _))

theorem keep_half {ι : Type*} (hs : Residues S err) (he : 0 ≤ err)
    (hw : 0 < W) (hz : 1 ≤ z) (I : Finset ι) (f : ι → ℕ)
    (hb : ∀ i ∈ I, Bounded S T (f i) W)
    (hr : ∀ i ∈ I, ∀ x ∈ S, rough z (quotient (f i) W x))
    (hcost : I.card * badCost B z (√(3*exp T)) err ≤ 1/2) :
    (S.card:ℝ)/2 ≤ ((S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) W x)).card:ℝ) := by
  let g (i : ι) := S.filter fun x => ¬clean B (quotient (f i) W x)
  have hf (i) (hi : i ∈ I) : ((g i).card:ℝ) ≤ badCost B z (√(3*exp T)) err * S.card :=
    bad_count hs he hw (hb i hi).quots (by positivity) hz (hr i hi) B
  have h := sum_event g (fun _ => badCost B z (√(3*exp T)) err) hf
  rw [sum_const,nsmul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg S.card))
  let G := S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) W x)
  have hsub : S ⊆ G ∪ I.biUnion g := by
    intro x hx
    by_cases hgood : ∀ i ∈ I, clean B (quotient (f i) W x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hgood⟩)
    push Not at hgood
    obtain ⟨i,hi,hbad⟩ := hgood
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hbad⟩⟩)
  have hsum : (S.card:ℝ) ≤ G.card + (I.biUnion g).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change _ ≤ (G.card:ℝ)
  linarith

theorem rough_length {q : ℕ} (hq : q ≠ 0) (hr : rough (exp z) q) :
    q.primeFactorsList.length * z ≤ log (q : ℝ) := by
  apply (Real.exp_le_exp).mp
  rw [exp_log (by positivity), exp_nat_mul]
  have h : ∀ (l : List ℕ), (∀ p ∈ l, exp z ≤ p) → exp z ^ l.length ≤ (l.prod:ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hp
      rw [List.length_cons,List.prod_cons,Nat.cast_mul,pow_succ']
      exact mul_le_mul (hp p (by simp)) (ih fun r hr' => hp r (by simp [hr'])) (by positivity)
        (by positivity)
  simpa only [Nat.prod_primeFactorsList hq] using h q.primeFactorsList
    (fun p hp => (hr p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)).le)
end
end E257.Sieve

/- PoolScale257 -/
namespace E257.Pool
open Finset Real Filter Sieve
noncomputable section
variable {R W j a x : ℕ} {t η : ℝ}

def modulus (R : ℕ) := (Nat.factorial (2*R+2))^2
def rate (R : ℕ) := 1 / (200000 * (R:ℝ)^4)
def num (t : ℝ) (W : ℕ) := ⌊exp t / W⌋₊
def start (t : ℝ) (W : ℕ) := W * (num t W + 1)

theorem mod_pos (R : ℕ) : 0 < modulus R := pow_pos (Nat.factorial_pos _) _

theorem mod_small (p : ℕ) (hp : p.Prime) (h : p ≤ 2*1*R) : p ∣ modulus R :=
  (Nat.dvd_factorial hp.pos (by omega : p ≤ 2*R+2)).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))

theorem exact_factors (ha : modulus R ∣ a) (hj : 0 < j) (hj' : j ≤ R) (x : ℕ) :
    Nat.gcd (a+j) (modulus R) = j ∧
    Nat.Coprime (quotient (a+j) (modulus R) x) (modulus R) := by
  let F := Nat.factorial (2*R+2)
  have hd : j ∣ F := Nat.dvd_factorial hj (by omega)
  have hd' : j ∣ modulus R := hd.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  have hg : Nat.gcd (a+j) (modulus R) = j := by
    obtain ⟨c,rfl⟩ := ha
    rw [add_comm,Nat.gcd_add_mul_left_left,Nat.gcd_eq_left hd']
  refine ⟨hg,?_⟩
  have h : modulus R ∣ a + modulus R * x := dvd_add ha (dvd_mul_right _ _)
  obtain ⟨d,hd⟩ := hd
  obtain ⟨c,hc⟩ := h
  have he : val (a+j) (modulus R) x = j*(1+d*c*F) := by
    unfold Sieve.val
    rw [add_right_comm,hc]
    change F^2*c+j = _
    rw [hd]
    ring
  rw [quotient,hg,he,Nat.mul_div_cancel_left _ hj]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem rate_ok (hR : 0 < R) : 0 < rate R ∧ rate R ≤ 1 := by
  unfold rate
  have h : (1:ℝ) ≤ R := by exact_mod_cast hR
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  linarith [show (1:ℝ) ≤ (R:ℝ)^4 from one_le_pow₀ h]

theorem rate_cut (hr : R ≤ depth t) :
    Z t 1 (depth t) R = exp (rate R*t) := by
  rw [Z,cut,divisor_low hr,rate,Nat.cast_one,mul_one]
  congr 1
  ring

theorem progression (hw : 0 < W) (t : ℝ) (hx : x < num t W) :
    exp t < (val (start t W) W x:ℝ) ∧ (val (start t W) W x:ℝ) ≤ 2*exp t := by
  have h1 : (0:ℝ) < W := by exact_mod_cast hw
  have h2 : exp t < ((num t W:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  have h3 : (num t W:ℝ)*W ≤ exp t :=
    (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
  have h4 : (x:ℝ)+1 ≤ num t W := by exact_mod_cast hx
  unfold Sieve.val start
  push_cast
  constructor
  · linarith [mul_nonneg h1.le (Nat.cast_nonneg (α:=ℝ) x)]
  · linarith [mul_le_mul_of_nonneg_left h4 h1.le]

theorem many (hw : 0 < W) :
    ∀ᶠ t : ℝ in atTop, exp (98*t/100) ≤ num t W := by
  have h : Tendsto (fun t : ℝ => exp ((1/50)*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/50))
  filter_upwards [h.eventually (eventually_ge_atTop (2*W:ℝ)),eventually_ge_atTop (0:ℝ)]
    with t ht ht'
  have he : 1 ≤ exp (98*t/100) := one_le_exp (by positivity)
  have h' := mul_le_mul_of_nonneg_right ht (exp_pos (98*t/100)).le
  rw [← exp_add,show 1/50*t+98*t/100 = t by ring] at h'
  have h1 : (0:ℝ) < W := by exact_mod_cast hw
  have h2 : exp t < ((num t W:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  apply le_of_mul_le_mul_right _ h1
  linarith [mul_le_mul_of_nonneg_right he h1.le]

theorem room (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, 1 < t ∧ Room t 1 (depth t) ∧ R ≤ depth t ∧ (R:ℝ) ≤ exp t := by
  filter_upwards [regular (show (0:ℝ)<1 by norm_num),
    tendsto_log_atTop.eventually (eventually_ge_atTop (R:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (R:ℝ))] with t ht hl he
  have h1 : ((1:ℕ):ℝ) ≤ t^((1:ℝ)/10) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow ht.1.le (by norm_num)
  exact ⟨ht.1,(ht.2 1 (by decide) h1).1,Nat.cast_le.mp
    (le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) R]) (Nat.le_ceil (100*log t))),he⟩
end
end E257.Pool

/- PoolCost257 -/
namespace E257.Pool
open Finset Real Filter Sieve
noncomputable section

theorem exp_decay {a : ℝ} (ha : a < 0) :
    Tendsto (fun t : ℝ => exp (a*t)) atTop (nhds 0) :=
  tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)

theorem small_cost {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2 * exp (η*t/3) →
      R * badCost B (exp (η*t)) (√(3 * exp t)) (exp (-3*t/4)) ≤ 1/2 := by
  have h₁ := (exp_decay (show -η < 0 by linarith)).const_mul 16
  have h₂ := (exp_decay (by norm_num : (-1/4:ℝ)<0)).const_mul (√3)
  have h₃ := (exp_decay (show η/3-η < 0 by linarith)).const_mul 16
  have h₄ := (exp_decay (show η/3-3/4 < 0 by linarith)).const_mul 2
  let f (t : ℝ) := (R:ℝ) * (16 * exp (-η*t) + √3 * exp (-1/4*t) +
    (16 * exp ((η/3-η)*t) + 2 * exp ((η/3-3/4)*t)))
  have h : Tendsto f atTop (nhds 0) := by
    simpa only [mul_zero,add_zero] using ((h₁.add h₂).add (h₃.add h₄)).const_mul (R:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with t ht
  intro B hb
  refine le_trans ?_ (le_of_lt ht)
  unfold f badCost
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hs : √(exp t) = exp (t/2) := by
    rw [← Real.sqrt_sq (exp_pos (t/2)).le,sq,← exp_add,add_halves]
  rw [sqrt_mul (by norm_num),hs]
  apply add_le_add
  · rw [mul_assoc,← exp_add,show t/2+-3*t/4 = -1/4*t by ring,neg_mul, exp_neg,div_eq_mul_inv]
  · refine le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_
    rw [mul_add,div_eq_mul_inv 8,← exp_neg]
    rw [show (η/3-η)*t = η*t/3+ -(η*t) by ring,
      show (η/3-3/4)*t = η*t/3 + -3*t/4 by ring, exp_add,exp_add]
    exact le_of_eq (by ring)
end
end E257.Pool

/- Series257 -/
/- Arbitrary positive supports and integer bases. Line references are to the
   308-line source of 25 December. The power-series argument adapts Erdos69. -/
open Finset
namespace E257
noncomputable section
open scoped Classical
variable (A : Set ℕ) (b : ℕ)
def wt (d : ℕ) : ℤ := if d ∈ A then 1 else 0
def F (n : ℕ) : ℤ := ∑ d ∈ n.divisors, wt A d
def term (m d : ℕ) : ℝ :=
  if d ∈ A ∧ d ≠ 0 then (b:ℝ)^(m%d) / ((b:ℝ)^d - 1) else 0
def T (m : ℕ) : ℝ := ∑' d, term A b m d
def S : ℝ := ∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0

theorem initial : T A b 0 = S A b := by
  apply tsum_congr
  intro d
  by_cases hd : d = 0
  · simp [term,hd]
  · simp [term,hd]

variable {b} (hb : 2 ≤ b)
include hb
theorem denom {d : ℕ} (hd : d ≠ 0) : 0 < (b:ℝ)^d - 1 := by
  have h : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact sub_pos.mpr (one_lt_pow₀ h hd)

theorem term_sum (m : ℕ) : Summable (term A b m) := by
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : (1:ℝ) < b := by linarith
  have hp : 0 < (b:ℝ) := by linarith
  have hg := (summable_geometric_of_lt_one (r := 1/(b:ℝ)) (by positivity)
    ((div_lt_one hp).mpr h)).mul_left (2*(b:ℝ)^m)
  apply Summable.of_nonneg_of_le _ _ hg
  · intro d
    unfold term
    split
    · rename_i hd
      exact div_nonneg (by positivity) (denom hb hd.2).le
    · exact le_rfl
  · intro d
    unfold term
    split
    · rename_i hd
      have hi : (2:ℝ) ≤ (b:ℝ)^d :=
        hb2.trans (by simpa using pow_le_pow_right₀ h.le (Nat.pos_of_ne_zero hd.2))
      have he := pow_le_pow_right₀ h.le (Nat.mod_le m d)
      have hr := denom hb hd.2
      rw [div_pow,one_pow]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ (b:ℝ)^d by positivity),
        mul_nonneg (show 0 ≤ (b:ℝ)^m by positivity) (sub_nonneg.mpr hi)]
    · positivity

theorem strict (hi : A.Infinite) {m : ℕ} (hm : 0 < m) : T A b 0 < T A b m := by
  obtain ⟨d,hd,hdm⟩ := hi.exists_gt m
  have hh : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  apply Summable.tsum_lt_tsum (i:=d) _ _ (term_sum A hb 0) (term_sum A hb m)
  · intro t
    simp only [term,Nat.zero_mod,pow_zero]
    split
    · rename_i ht
      exact div_le_div_of_nonneg_right (one_le_pow₀ hh.le) (denom hb ht.2).le
    · exact le_rfl
  · have hd0 : d ≠ 0 := by omega
    simp only [term,ite_eq_left (And.intro hd hd0),Nat.zero_mod,pow_zero,Nat.mod_eq_of_lt hdm]
    exact (div_lt_div_iff_of_pos_right (denom hb hd0)).mpr (one_lt_pow₀ hh hm.ne')

theorem term_step (m d : ℕ) :
    b * term A b m d - term A b (m+1) d =
    if d ∈ (m+1).divisors then (wt A d : ℝ) else 0 := by
  by_cases hA : d ∈ A
  · by_cases h : d = 0
    · simp [h,term,Nat.mem_divisors]
    have hd := Nat.pos_of_ne_zero h
    have r := Nat.mod_lt m hd
    have hs := denom hb h
    have e : (m+1)%d = (m%d + 1)%d := (Nat.mod_add_mod _ _ _).symm
    simp only [term,ite_eq_left (And.intro hA h),wt,ite_eq_left hA,Nat.mem_divisors,
      Int.cast_one,Nat.dvd_iff_mod_eq_zero, e]
    by_cases h1 : m%d + 1 = d
    · rw [h1,Nat.mod_self,ite_eq_left ⟨rfl,by omega⟩,pow_zero]
      field_simp
      rw [show (b:ℝ)^d = (b:ℝ)^(m%d) * b from (congrArg (fun j => (b:ℝ)^j) h1.symm).trans (pow_succ _ _)]
      ring
    · rw [Nat.mod_eq_of_lt (show m%d+1 < d by omega), ite_eq_right (by omega), pow_succ]
      ring
  · simp [term,hA,wt]

theorem step (m : ℕ) : (b:ℝ) * T A b m - T A b (m+1) = F A (m+1) := by
  unfold T
  rw [← tsum_mul_left, ← ((term_sum A hb m).mul_left _).tsum_sub (term_sum A hb (m+1))]
  simp_rw [term_step A hb]
  rw [tsum_eq_sum (s:=(m+1).divisors) (fun d hd => ite_eq_right hd)]
  simp only [F,Int.cast_sum]
  exact sum_congr rfl fun d hd => ite_eq_left hd

/-- Existence of one positive denominator and an integral scaled tail at every depth. -/
theorem integer_tails (hr : ¬ Irrational (S A b)) :
    ∃ D : ℤ, 0 < D ∧ ∃ u : ℕ → ℤ,
      (∀ m, (u m : ℝ) = D * T A b m) ∧
      ∀ m, u (m+1) = b * u m - D * F A (m+1) := by
  rw [irrational_iff_ne_rational] at hr
  push Not at hr
  obtain ⟨x,y,hy,h⟩ := hr
  have h0 : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  let D := y*y
  have hi : ∀ m, ∃ z : ℤ, (z:ℝ) = D * T A b m := by
    intro m
    induction m with
    | zero =>
      refine ⟨x*y, ?_⟩
      rw [initial,h]
      dsimp [D]
      push_cast
      field_simp
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨b*z-D*F A (m+1),?_⟩
      push_cast
      rw [hz]
      linear_combination (D:ℝ) * step A hb m
  choose u hu using hi
  refine ⟨D,mul_self_pos.mpr hy,u,hu,?_⟩
  intro m
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [hu,hu]
  linear_combination -(D:ℝ) * step A hb m

theorem unit_gap (hi : A.Infinite) {D : ℤ} (hD : 0 < D) {u : ℕ → ℤ}
    (hu : ∀ m, (u m : ℝ) = D * T A b m) {m : ℕ} (hm : 0 < m) :
    u 0 + 1 ≤ u m := by
  have h := mul_lt_mul_of_pos_left (strict A hb hi hm) (show 0 < (D:ℝ) by exact_mod_cast hD)
  rw [← hu,← hu] at h
  exact Int.add_one_le_of_lt (by exact_mod_cast h)

omit hb in
theorem backward {u : ℕ → ℤ} {D : ℤ}
    (hu : ∀ m, u (m+1) = b * u m - D * F A (m+1)) (m K : ℕ) :
    u (m+K) = (b:ℤ)^K * u m - D * ∑ j ∈ range K, (b:ℤ)^(K-1-j) * F A (m+j+1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc,hu,ih,sum_range_succ]
    have h : (∑ j ∈ range K, (b:ℤ)^(K+1-1-j) * F A (m+j+1)) =
        b * ∑ j ∈ range K, (b:ℤ)^(K-1-j) * F A (m+j+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [show K+1-1-j = K-1-j+1 by omega,pow_succ]
      ring
    rw [h,pow_succ,show K+1-1-K=0 by omega,pow_zero]
    ring
end
end E257

/- Layers257 -/
/- Lines 57–63, 249–258 and 275–284. Label and depth indices start at zero. -/
open Finset
namespace E257
noncomputable section
open scoped Classical
def meets (L : ℕ → ℕ) (k d : ℕ) := ∀ i < k, ¬ Nat.Coprime d (L i)
def G (A : Set ℕ) (L : ℕ → ℕ) (k n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors with meets L k d, wt A d

structure Scale where
  s : ℕ
  X : ℝ
  U : ℝ
  Z : ℝ
  banned : Finset ℕ

def freePart (P : Scale) (e : ℕ) : Prop :=
  Squarefree e ∧ ∀ p : ℕ, p.Prime → p ∣ e → P.Z < p ∧ p ∉ P.banned

def Witness (A : Set ℕ) (P : Scale) : Prop :=
  ∃ d : ℕ, d ∈ A ∧ (d:ℝ) ≤ 3 * P.X ∧ P.s < d.primeFactors.card ∧
    d.primeFactors.card ≤ d.primeFactorsList.length ∧ (d.primeFactorsList.length:ℝ) ≤ P.U ∧
    ∃ c e : ℕ, d = c*e ∧ (c:ℝ) ≤ P.X ^ (1 / P.U^2) ∧ 1 < e ∧ freePart P e

structure Good (P : Scale) (n c : ℕ) : Prop where
  nz : n ≠ 0
  size : (n:ℝ) ≤ 3 * P.X
  budget : (n.primeFactorsList.length:ℝ) ≤ P.U
  small : (c:ℝ) ≤ P.X ^ (1 / P.U^2)
  split : ∃ e, n = c * e ∧ freePart P e

structure Labels (P : Scale) (L : ℕ → ℕ) : Prop where
  disj : ∀ i < P.s, ∀ j < P.s, i ≠ j → Nat.Coprime (L i) (L j)
  small : ∀ i < P.s, ∀ p : ℕ, p.Prime → p ∣ L i → (p:ℝ) ≤ P.Z

variable {A : Set ℕ} {P : Scale} {L y : ℕ → ℕ}
theorem G_zero (A : Set ℕ) (L : ℕ → ℕ) (n : ℕ) : G A L 0 n = F A n := by
  simp [G,meets,F]

theorem G_step (A : Set ℕ) (L : ℕ → ℕ) (k n : ℕ) (hn : n ≠ 0)
    (hl : L k ≠ 0) (hc : Nat.Coprime n (L k)) :
    G A L k n = G A L k (L k * n) - G A L (k+1) (L k * n) := by
  let B := (L k*n).divisors.filter (meets L k)
  have h1 : B.filter (fun d => Nat.Coprime d (L k)) = n.divisors.filter (meets L k) := by
    ext d
    simp only [B,mem_filter,Nat.mem_divisors,Nat.mul_ne_zero hl hn,hn,ne_eq,
      not_false_eq_true,and_true]
    exact ⟨fun ⟨⟨hd,hm⟩,h⟩ => ⟨h.dvd_of_dvd_mul_left hd,hm⟩,
      fun ⟨hd,hm⟩ => ⟨⟨hd.trans (dvd_mul_left _ _),hm⟩,hc.of_dvd_left hd⟩⟩
  have h2 : B.filter (fun d => ¬ Nat.Coprime d (L k)) =
      (L k*n).divisors.filter (meets L (k+1)) := by
    ext d
    simp only [B,mem_filter,meets,Nat.forall_lt_succ_right,and_assoc]
  have a := sum_filter_add_sum_filter_not B (fun d => Nat.Coprime d (L k)) (wt A)
  rw [h1,h2] at a
  exact eq_sub_of_add_eq a

theorem telescope (A : Set ℕ) (L y : ℕ → ℕ) (s : ℕ)
    (nz : ∀ i ≤ s, y i ≠ 0)
    (next : ∀ i < s, y (i+1) = L i * y i ∧ Nat.Coprime (y i) (L i)) :
    F A (y 0) = (∑ i ∈ range s, (-1:ℤ)^i * G A L i (y (i+1))) +
                  (-1:ℤ)^s * G A L s (y s) := by
  let v : ℕ → ℤ := fun i => (-1:ℤ)^i * G A L i (y i)
  have a : ∀ i < s, (-1:ℤ)^i * G A L i (y (i+1)) = v i - v (i+1) := by
    intro i hi
    obtain ⟨he,hc⟩ := next i hi
    have hl : L i ≠ 0 := by
      intro h
      apply nz (i+1) hi
      rw [he,h,zero_mul]
    dsimp [v]
    rw [G_step A L i (y i) (nz i hi.le) hl hc, ← he,pow_succ]
    ring
  rw [sum_congr rfl (fun i hi => a i (mem_range.mp hi)),sum_range_sub']
  simp [v,G_zero]

theorem many_factors {d p : ℕ} (hl : Labels P L) (hm : meets L P.s d)
    (hd : d ≠ 0) (hp : p.Prime) (pd : p ∣ d) (large : P.Z < p) :
    P.s < d.primeFactors.card := by
  have ex : ∀ i : Fin P.s, ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ q ∣ L i :=
    fun i => Nat.Prime.not_coprime_iff_dvd.mp (hm i i.isLt)
  choose q hq using ex
  have hinj : Function.Injective q := by
    intro i j hij
    by_contra h
    have hcp := hl.disj i i.isLt j j.isLt (fun he => h (Fin.ext he))
    have a := Nat.dvd_gcd (hq i).2.2 (show q i ∣ L j by rw [hij]; exact (hq j).2.2)
    rw [hcp.gcd_eq_one] at a
    exact (hq i).1.not_dvd_one a
  have sub : univ.image q ⊆ d.primeFactors.erase p := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    refine mem_erase.mpr ⟨?_,Nat.mem_primeFactors.mpr ⟨(hq i).1,(hq i).2.1,hd⟩⟩
    intro he
    have h := hl.small i i.isLt (q i) (hq i).1 (hq i).2.2
    rw [he] at h
    exact not_lt_of_ge h large
  have m : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,pd,hd⟩
  have a := card_le_card sub
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,card_erase_of_mem m] at a
  have := card_pos.mpr (show d.primeFactors.Nonempty from ⟨p,m⟩)
  omega

theorem cutoff {n c d : ℕ} (hg : Good P n c) (hl : Labels P L)
    (ha : d ∈ A) (hd : d ∣ n) (hm : meets L P.s d) (hn : ¬ d ∣ c) :
    Witness A P := by
  obtain ⟨e,he,hsq,hpr⟩ := hg.split
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hg.nz hd
  have hc : c ≠ 0 := by intro h; exact hg.nz (by rw [he,h,zero_mul])
  obtain ⟨a,r,ha',hr,har⟩ := Nat.dvd_mul.mp (he ▸ hd : d ∣ c * e)
  have hr0 : r ≠ 0 := by intro h; exact hd0 (by rw [← har,h,mul_zero])
  have hr1 : r ≠ 1 := by intro h; apply hn; rw [← har,h,mul_one]; exact ha'
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hr1
  have hpn : p ∣ d := by rw [← har]; exact hpd.trans (dvd_mul_left _ _)
  refine ⟨d,ha,le_trans ?_ hg.size,many_factors hl hm hd0 hp hpn
    (hpr p hp (hpd.trans hr)).1,?_,le_trans ?_ hg.budget,a,r,har.symm,
    le_trans ?_ hg.small,by omega,hsq.squarefree_of_dvd hr,?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hg.nz) hd
  · exact List.toFinset_card_le _
  · exact_mod_cast (Nat.primeFactorsList_sublist_of_dvd hd hg.nz).length_le
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc) ha'
  · exact fun q hq hqr => hpr q hq (hqr.trans hr)

theorem fixed {n c : ℕ} (hg : Good P n c) (hl : Labels P L)
    (hn : ¬ Witness A P) : G A L P.s n = G A L P.s c := by
  obtain ⟨e,he,_⟩ := hg.split
  have hcn : c ∣ n := ⟨e,he⟩
  have hc := ne_zero_of_dvd_ne_zero hg.nz hcn
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h1).trans hcn,hg.nz⟩,h2⟩
  · intro d hdn hdc
    obtain ⟨h1,h2⟩ := mem_filter.mp hdn
    apply ite_eq_right
    intro ha
    exact hn (cutoff hg hl ha (Nat.dvd_of_mem_divisors h1) h2
      fun h => hdc (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,hc⟩,h2⟩))
end
end E257

/- Matrix257 -/
/- The block identity and the determinant size estimate are from C. M. Hong's
   Erdos69.lean, lines 225–263. The last theorem allows arbitrary base and
   nonuniform diagonal targets. -/
open Matrix Finset
namespace E257
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem det_divisible (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (E : Matrix ι ι ℤ) (z : ℤ) (hz : z ≠ 0) (hs : Fintype.card κ ≤ Fintype.card ι) :
    z ^ (Fintype.card ι - Fintype.card κ) ∣ (A * B + z • E).det := by
  have h :
      fromBlocks (1 : Matrix κ κ ℤ) (-B) A (z • E) *
        fromBlocks (z • (1 : Matrix κ κ ℤ)) (0 : Matrix κ ι ℤ) (0 : Matrix ι κ ℤ) 1 =
      fromBlocks (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ) (0 : Matrix ι κ ℤ)
        (z • (1 : Matrix ι ι ℤ)) * fromBlocks (z • (1 : Matrix κ κ ℤ)) (-B) A E := by
    simp only [fromBlocks_multiply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, smul_zero]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, det_fromBlocks_one₁₁, Matrix.mul_neg, sub_neg_eq_add,
      det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_smul, det_smul,
      det_one, det_one, mul_one, mul_one, mul_one, one_mul, add_comm] at hd
  refine ⟨(fromBlocks (z • (1 : Matrix κ κ ℤ)) (-B) A E).det, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card κ) hz)
  rw [hd, mul_right_comm (z ^ (_ - _)), ← pow_add, Nat.sub_add_cancel hs]

theorem det_bound (V : Matrix ι ι ℤ) :
    |V.det| ≤ ∏ j, ∑ i, |V i j| := by
  classical
  let f : (ι → ι) → ℤ := fun g => ∏ i, |V (g i) i|
  let e : Equiv.Perm ι → (ι → ι) := fun σ => σ
  have inj : Function.Injective e := by
    intro a b hab
    exact Equiv.ext (congrFun hab)
  rw [Matrix.det_apply', Fintype.prod_sum (fun j i => |V i j|)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ σ : Equiv.Perm ι, f (e σ) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [abs_mul]
      have ha : |((↑(Equiv.Perm.sign σ) : ℤ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      simp only [Int.cast_id, ha, one_mul]
      exact map_prod (absHom : ℤ →*₀ ℤ) _ _
    _ = ∑ g ∈ univ.image e, f g := (Finset.sum_image inj.injOn).symm
    _ ≤ ∑ g, f g := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem impossible_matrix (V : Matrix ι ι ℤ) (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (E : Matrix ι ι ℤ) {b K : ℕ} (hb : 2 ≤ b)
    (hs : Fintype.card κ ≤ Fintype.card ι)
    (fac : V = A * B + (b:ℤ)^K • E)
    (hcol : ∀ j, (∑ i ∈ univ.erase j, |V i j|) < |V j j|)
    (hg : (∏ j, ∑ i, |V i j|) < (b:ℤ)^(K * (Fintype.card ι - Fintype.card κ))) :
    False := by
  have hb' : 0 < (b:ℤ) := by omega
  have hd := det_divisible A B E ((b:ℤ)^K) (by positivity) hs
  rw [← fac, ← pow_mul] at hd
  have hne : V.det ≠ 0 := by
    intro h
    have he : (V.map (fun x => (x:ℝ))).det = 0 := by
      rw [← Int.cast_det, h, Int.cast_zero]
    refine (det_ne_zero_of_sum_col_lt_diag ?_) he
    intro j
    simp only [Matrix.map_apply, Real.norm_eq_abs]
    exact_mod_cast hcol j
  have aux : V.det ∣ |V.det| := by
    rcases le_total 0 V.det with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact ⟨-1, by ring⟩
  have low := Int.le_of_dvd (abs_pos.mpr hne) (hd.trans aux)
  exact (not_lt.mpr (low.trans (det_bound V))) hg
end E257

/- Bridge257 -/
open Finset Matrix
namespace E257
noncomputable section
open scoped Classical

/-- A finite array of paths as in sections 3 and 4. Row i, column j, early
    depth h+1, stage l. The code combines the slice and the outgoing shift.
    No determinant, rank or constancy of the terminal divisor sum is assumed. -/
structure Paths (P : Scale) (K N r : ℕ) where
  start : Fin N → Fin N → ℕ
  y : Fin N → Fin N → ℕ → ℕ → ℕ
  lab : Fin N → ℕ → ℕ
  core : Fin N → ℕ → ℕ
  code : ℕ → ℕ → Fin N → Fin r
  independent : ∀ i, Labels P (lab i)
  init : ∀ i j h, h < K → y i j h 0 = start i j + h + 1
  nz : ∀ i j h, h < K → ∀ l ≤ P.s, y i j h l ≠ 0
  link : ∀ i j h, h < K → ∀ l < P.s, y i j h (l+1) = lab i l * y i j h l ∧
    Nat.Coprime (y i j h l) (lab i l)
  clean : ∀ i j h, h < K → Good P (y i j h P.s) (core i h)
  fiber : ∀ h < K, ∀ l < P.s, ∀ i i', code h l i = code h l i' →
    (∀ j, y i j h (l+1) = y i' j h (l+1)) ∧ (∀ u < l, lab i u = lab i' u)

variable {P : Scale} {K N r b : ℕ} (A : Set ℕ)
abbrev Slot (K s r : ℕ) := Option (Fin K × Fin s × Fin r)

theorem G_prefix {L L' : ℕ → ℕ} {l : ℕ} (he : ∀ u < l, L u = L' u) (v : ℕ) :
    G A L l v = G A L' l v := by
  have eq : meets L l = meets L' l := by
    funext d
    exact propext ⟨fun H u hu => by rw [← he u hu]; exact H u hu,
                    fun H u hu => by rw [he u hu]; exact H u hu⟩
  unfold G
  congr 1
  ext d
  simp only [mem_filter,eq]

variable (a : Paths P K N r)
theorem compress :
    ∃ g : ℕ → ℕ → Fin r → Fin N → ℤ, ∀ h < K, ∀ l < P.s, ∀ i j,
      g h l (a.code h l i) j = G A (a.lab i) l (a.y i j h (l+1)) := by
  have H : ∀ h l z j, ∃ v : ℤ, h < K → l < P.s → ∀ i, a.code h l i = z →
      v = G A (a.lab i) l (a.y i j h (l+1)) := by
    intro h l z j
    by_cases h0 : ∃ i, a.code h l i = z
    · obtain ⟨i,hi⟩ := h0
      refine ⟨G A (a.lab i) l (a.y i j h (l+1)),?_⟩
      intro hh hl i' hi'
      obtain ⟨hy,hL⟩ := a.fiber h hh l hl i i' (hi.trans hi'.symm)
      rw [hy j,G_prefix A hL]
    · exact ⟨0,fun _ _ i hi => (h0 ⟨i,hi⟩).elim⟩
  choose g hg using H
  exact ⟨g,fun h hh l hl i j => hg h l _ j hh hl i rfl⟩

def early (b : ℕ) (i j : Fin N) : ℤ :=
  ∑ h ∈ range K, (b:ℤ)^(K-1-h) * F A (a.start i j+h+1)

theorem early_factor (hn : ¬ Witness A P) (b : ℕ) :
    ∃ (R : Matrix (Fin N) (Slot K P.s r) ℤ) (C : Matrix (Slot K P.s r) (Fin N) ℤ),
       ∀ i j, early A a b i j = (R*C) i j := by
  obtain ⟨g,hg⟩ := compress A a
  let w := fun h : ℕ => (b:ℤ)^(K-1-h)
  let last := fun (i : Fin N) (h : ℕ) => (-1:ℤ)^P.s * G A (a.lab i) P.s (a.core i h)
  let R : Matrix (Fin N) (Slot K P.s r) ℤ := Matrix.of fun i k =>
    match k with
    | none => ∑ h ∈ range K, w h * last i h
    | some (h,l,z) => if z = a.code h l i then w h * (-1:ℤ)^l.val else 0
  let C : Matrix (Slot K P.s r) (Fin N) ℤ := Matrix.of fun k j =>
    match k with
    | none => 1
    | some (h,l,z) => g h l z j
  refine ⟨R,C,?_⟩
  intro i j
  unfold early
  rw [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [R,C,Matrix.of_apply,mul_one,Fintype.sum_prod_type,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  have ht := telescope A (a.lab i) (a.y i j h) P.s (a.nz i j h h.isLt) (a.link i j h h.isLt)
  rw [a.init i j h h.isLt,fixed (a.clean i j h h.isLt) (a.independent i) hn,
    ← Fin.sum_univ_eq_sum_range] at ht
  rw [ht,mul_add,mul_sum,add_comm]
  apply congrArg (fun z => w h * last i h + z)
  apply sum_congr rfl
  intro l _
  rw [hg h h.isLt l l.isLt,mul_assoc]

/-- The remaining analytic and construction input at one scale. No integer
    tail sequence or algebraic factorization appears in these hypotheses. -/
structure Sample (A : Set ℕ) (b D : ℕ) (P : Scale) where
  K : ℕ
  N : ℕ
  r : ℕ
  paths : Paths P K N r
  budget : 1 + K * P.s * r ≤ N
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  dominant : ∀ j, (∑ i ∈ univ.erase j, |T A b (paths.start i j + K)|) <
    |T A b (paths.start j j + K)|
  small : ∀ j, (D:ℝ) * (∑ i, |T A b (paths.start i j + K)|) ≤ bound
  size : bound ^ N < (b:ℝ) ^ (K * (N - (1 + K * P.s * r)))

theorem reject {D : ℕ} (hD : 0 < D) (hb : 2 ≤ b)
    (u : ℕ → ℤ) (hu : ∀ m, (u m : ℝ) = D * T A b m)
    (stepU : ∀ m, u (m+1) = b * u m - D * F A (m+1))
    (x : Sample A b D P) : Witness A P := by
  by_contra hn
  obtain ⟨R,C,fac⟩ := early_factor A x.paths hn b
  let V : Matrix (Fin x.N) (Fin x.N) ℤ := Matrix.of fun i j => u (x.paths.start i j+x.K)
  let E : Matrix (Fin x.N) (Fin x.N) ℤ := Matrix.of fun i j => u (x.paths.start i j)
  have hc : Fintype.card (Slot x.K P.s x.r) = 1 + x.K * P.s * x.r := by
    simp [Slot,mul_assoc,add_comm]
  have hv : ∀ i j, (↑|V i j| : ℝ) = (D:ℝ) * |T A b (x.paths.start i j + x.K)| := by
    intro i j
    simp only [V,of_apply,Int.cast_abs,hu,abs_mul,Nat.abs_cast]
  apply impossible_matrix V ((-(D:ℤ)) • R) C E (K:=x.K) hb
  · rw [hc,Fintype.card_fin]
    exact x.budget
  · ext i j
    rw [Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,← fac]
    simp only [V,E,of_apply,backward A stepU,early]
    ring
  · intro j
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_sum,hv]
    simp_rw [hv]
    rw [← mul_sum]
    exact mul_lt_mul_of_pos_left (x.dominant j) (by positivity)
  · rw [hc,Fintype.card_fin]
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_prod,Int.cast_pow,Int.cast_natCast]
    refine lt_of_le_of_lt ?_ x.size
    have aux : (∏ _ : Fin x.N, x.bound) = x.bound ^ x.N := by simp
    rw [← aux]
    apply prod_le_prod₀
    · intro i _; exact_mod_cast (show 0 ≤ ∑ j, |V j i| from sum_nonneg fun j _ => abs_nonneg _)
    · intro j _
      rw [Int.cast_sum]
      simp_rw [hv]
      rw [← mul_sum]
      exact x.small j

theorem scale_of_rational (hb : 2 ≤ b) (hr : ¬ Irrational (S A b)) :
    ∃ D : ℕ, 0 < D ∧ ∀ Q : Scale, Nonempty (Sample A b D Q) → Witness A Q := by
  obtain ⟨q,hq,u,hu,hs⟩ := integer_tails A hb hr
  refine ⟨q.toNat,by omega,?_⟩
  intro Q hx
  obtain ⟨x⟩ := hx
  apply reject A (by omega) hb u _ _ x
  · intro m
    rw [hu,← Int.cast_natCast,Int.toNat_of_nonneg hq.le]
  · intro m
    rw [hs,Int.toNat_of_nonneg hq.le]
end
end E257

/- Signal257 -/
open Finset
namespace E257
noncomputable section
open scoped Classical
variable (A : Set ℕ) {b D K N r : ℕ} {P : Scale}

theorem T_pos (hb : 2 ≤ b) (m : ℕ) : 0 ≤ T A b m := by
  apply tsum_nonneg
  intro d
  unfold term
  split
  · rename_i h
    exact div_nonneg (by positivity) (denom hb h.2).le
  · exact le_rfl

/-- Lemma 4, the deterministic inference from a short remaining tail. -/
theorem surplus (hb : 2 ≤ b) (hi : A.Infinite) {q : ℤ} (hq : 0 < q)
    {u : ℕ → ℤ} (hu : ∀ m, (u m : ℝ) = q * T A b m)
    (hs : ∀ m, u (m+1) = b * u m - q * F A (m+1)) {m R : ℕ} (hm : 0 < m)
    (hr : u (m+R) < (b:ℤ)^R) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ R ∧ ∃ d ∈ A, d ∣ m+j ∧ ¬ d ∣ j := by
  by_contra! hn
  have le : ∀ i ∈ range R, F A (m+i+1) ≤ F A (0+i+1) := by
    intro i hi'
    have hr' := mem_range.mp hi'
    rw [zero_add,add_assoc]
    let f := fun n : ℕ => n.divisors.filter (· ∈ A)
    have hsub : f (m+(i+1)) ⊆ f (i+1) := by
      intro d hd
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hn (i+1) (by omega) hr' d h₂
        (Nat.mem_divisors.mp h₁).1,by omega⟩,h₂⟩
    simpa [f,F,wt,← sum_filter] using (show (↑(f (m+(i+1))).card : ℤ) ≤ (f (i+1)).card by
      exact_mod_cast card_le_card hsub)
  have hle := sum_le_sum (s:=range R) fun i hi' =>
    mul_le_mul_of_nonneg_left (le i hi') (show (0:ℤ) ≤ (b:ℤ)^(R-1-i) by positivity)
  have huR : 0 ≤ u (0+R) := by
    suffices he : (0:ℝ) ≤ (u (0+R) : ℝ) by exact_mod_cast he
    rw [hu]
    exact mul_nonneg (by positivity) (T_pos A hb _)
  rw [backward A hs] at huR hr
  have hgap := unit_gap A hb hi hq hu hm
  linarith [mul_le_mul_of_nonneg_left hle hq.le,
    mul_le_mul_of_nonneg_left hgap (show (0:ℤ) ≤ (b:ℤ)^R by positivity)]

/-- Unscaled cost of off-diagonal signal terms and all later tails. -/
def error (b : ℕ) (p : Paths P K N r) (j : Fin N) :=
  (∑ i ∈ univ.erase j, (F A (p.start i j + K + 1) : ℝ)) +
    ∑ i, T A b (p.start i j + K + 1)

/-- Finite estimates needed before the matrix argument, lines 260–270. -/
structure Signals (b D : ℕ) (P : Scale) (K : ℕ) where
  N : ℕ
  r : ℕ
  p : Paths P K N r
  budget : 1 + K * P.s * r ≤ N
  t : ℝ
  lo : 1 < t
  high : ℝ
  diag : ∀ j, t ≤ (F A (p.start j j + K + 1) : ℝ)
  cap : ∀ j, (F A (p.start j j + K + 1) : ℝ) ≤ high
  noise : ∀ j, error A b p j ≤ Real.sqrt t
  bound : ℝ
  pos : 0 ≤ bound
  scaled : (D:ℝ) * (high + Real.sqrt t) ≤ b * bound
  size : bound ^ N < (b:ℝ) ^ (K * (N - (1 + K * P.s * r)))

theorem to_sample (hb : 2 ≤ b) (x : Signals A b D P K) : Nonempty (Sample A b D P) := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have small : Real.sqrt x.t < x.t := by
    nlinarith [x.lo, Real.sq_sqrt (show 0 ≤ x.t by linarith [x.lo])]
  have main : ∀ j, b * (∑ i, |T A b (x.p.start i j + K)|) =
      error A b x.p j + (F A (x.p.start j j+K+1) : ℝ) := by
    intro j
    simp_rw [abs_of_nonneg (T_pos A hb _)]
    rw [mul_sum]
    have ha (i) := sub_eq_iff_eq_add.mp (step A hb (x.p.start i j+K))
    simp_rw [ha,sum_add_distrib]
    unfold error
    rw [add_right_comm, sum_erase_add _ _ (mem_univ j)]
  refine ⟨⟨K,x.N,x.r,x.p,x.budget,x.bound,x.pos,?_,?_,x.size⟩⟩
  · intro j
    have h := main j
    rw [← sum_erase_add _ _ (mem_univ j),mul_add,abs_of_nonneg (T_pos A hb _)] at h
    apply (mul_lt_mul_iff_right₀ hp).mp
    rw [abs_of_nonneg (T_pos A hb _)]
    linarith [step A hb (x.p.start j j+K),T_pos A hb (x.p.start j j+K+1),x.diag j,x.noise j]
  · intro j
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_left_comm,main]
    exact (mul_le_mul_of_nonneg_left (by linarith [x.cap j,x.noise j])
      (show (0:ℝ) ≤ D by positivity)).trans x.scaled
end
end E257

/- Lambert257 -/
/- The sum over future multiples, including the exchange of both infinite sums. -/
open Finset
namespace E257
noncomputable section
open scoped Classical
variable (A : Set ℕ) {b : ℕ} (hb : 2 ≤ b)
def entry (b d n : ℕ) : ℝ :=
  if d ∈ n.divisors then (wt A d:ℝ) * (1/(b:ℝ))^n else 0

include hb
theorem row (d : ℕ) : HasSum (entry A b d) (term A b 0 d) := by
  by_cases hd : d ∈ A ∧ d ≠ 0
  · let f : ℕ → ℕ := fun i => d * (i+1)
    have inj : Function.Injective f := fun i j h =>
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.2) h)
    have hz : ∀ x ∉ Set.range f, entry A b d x = 0 := by
      intro x hx
      apply ite_eq_right
      intro h
      obtain ⟨⟨m,rfl⟩,h0⟩ := Nat.mem_divisors.mp h
      cases m with
      | zero => simp at h0
      | succ m => exact hx ⟨m,rfl⟩
    apply (inj.hasSum_iff hz).mp
    have hh : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have bp : (0:ℝ) < b := by linarith
    have hr : (1/(b:ℝ))^d < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one bp).mpr hh) hd.2
    have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left ((1/(b:ℝ))^d)
    have eq : term A b 0 d = (1/(b:ℝ))^d * (1-(1/(b:ℝ))^d)⁻¹ := by
      have := denom hb hd.2
      simp only [term,ite_eq_left hd,Nat.zero_mod,pow_zero,div_pow,one_pow]
      field_simp
    rw [eq]
    refine h.congr_fun ?_
    intro i
    have hm : d ∈ (f i).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.mul_ne_zero hd.2 (Nat.succ_ne_zero i)⟩
    simp only [Function.comp_apply,entry,ite_eq_left hm,f,pow_mul,pow_succ,wt,ite_eq_left hd.1,Int.cast_one]
    ring
  · have hz : entry A b d = fun _ => 0 := by
      funext n
      by_cases hx : d ∈ A
      · have h0 : d = 0 := by by_contra h; exact hd ⟨hx,h⟩
        simp [entry,h0]
      · simp [entry,wt,hx]
    rw [hz,term,ite_eq_right hd]
    exact hasSum_zero

theorem lambert_series : HasSum (fun n => (F A n:ℝ) * (1/(b:ℝ))^n) (S A b) := by
  have hs : Summable (Function.uncurry (entry A b)) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry,entry,wt]; split_ifs <;> positivity)).mpr
    refine ⟨fun d => (row A hb d).summable, ?_⟩
    simp only [Function.uncurry,fun d => (row A hb d).tsum_eq]
    exact term_sum A hb 0
  have col (n : ℕ) : (∑' d, entry A b d n) = (F A n:ℝ) * (1/(b:ℝ))^n := by
    rw [tsum_eq_sum (f:=fun d => entry A b d n) (s:=n.divisors) (fun d hd => ite_eq_right hd)]
    simp only [F, Int.cast_sum, sum_mul]
    exact sum_congr rfl (fun d hd => ite_eq_left hd)
  have hc := hs.prod_symm.prod.hasSum
  simp only [Function.uncurry, Prod.swap_prod_mk, col] at hc
  convert hc using 1
  rw [← initial]
  unfold T
  simpa only [fun d => (row A hb d).tsum_eq, col] using hs.tsum_comm.symm

theorem tail_series (m : ℕ) :
    HasSum (fun j : ℕ => (F A (m+j+1):ℝ) * (1/(b:ℝ))^(j+1)) (T A b m) := by
  induction m with
  | zero =>
    have h := (hasSum_nat_add_iff' 1).mpr (lambert_series A hb)
    simpa [initial,F] using h
  | succ m ih =>
    have h := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (b:ℝ)
    have h0 : (b:ℝ) ≠ 0 := by positivity
    simp only [sum_range_one,add_zero,Nat.zero_add,pow_one] at h
    have eq : T A b (m+1) = (b:ℝ) * (T A b m - (F A (m+1):ℝ)*(1/b)) := by
      rw [mul_sub]
      have t := step A hb m
      rw [sub_eq_iff_eq_add.mp t]
      field_simp
      ring
    rw [eq]
    refine h.congr_fun ?_
    intro j
    rw [show m+1+j = m+(j+1) by omega,pow_succ _ (j+1)]
    field_simp
end
end E257

/- MeanF257 -/
namespace E257.Sieve
open Finset Real
open scoped Classical
noncomputable section
variable (A : Set ℕ) {S : Finset ℕ} {a W N n j : ℕ} {t : ℝ} {f : Fin 1 → ℕ → ℕ}

theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1*p.2) := by
    intro k hk
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hk
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨hu,left_ne_zero_of_mul hne⟩,Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hne⟩⟩,he⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_product] at hh
  unfold tau
  exact_mod_cast hh

theorem F_bound (a : ℕ) : 0 ≤ (F A a:ℝ) ∧ (F A a:ℝ) ≤ tau a := by
  have h : F A a = ((a.divisors.filter (· ∈ A)).card : ℤ) := by
    simp [F,wt]
  rw [h,Int.cast_natCast]
  exact ⟨by positivity, Nat.cast_le.mpr (card_filter_le _ _)⟩

theorem F_sum (a W : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, (F A (val a W x):ℝ) ≤ tau (Nat.gcd a W) *
      ∑ x ∈ S, tau (quotient a W x) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  refine (F_bound A _).2.trans ?_
  conv_lhs => rw [val_factor]
  exact tau_mul _ _

def major (j : ℕ) := 40000000000000*(j:ℝ)^13*exp ((j:ℝ)/4)

theorem major_large (hj : 0 < j) : 40000000000000*(j:ℝ)^13 ≤ major j :=
  le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

theorem after_depth (ht : 1 < t) (hj : depth t < j) : t^2 ≤ exp ((j:ℝ)/4) := by
  have h : 100*log t ≤ (j:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hj.le)
  rw [← exp_log (show 0 < t^2 by positivity),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem Column.mean_one (hc : Column S t 1 n W f) (ht : 1 < t)
    (hj : 0 < j) (hg : Nat.gcd (f 0 j) W ∣ j) (hb : Bounded S t (f 0 j) W) :
    ∑ x ∈ S, (F A (val (f 0 j) W x):ℝ) ≤ major j * S.card := by
  have hg1 := (tau_le_self _).trans (Nat.cast_le.mpr (Nat.le_of_dvd hj hg))
  have h0 : 0 ≤ tau (Nat.gcd (f 0 j) W) := by unfold tau; positivity
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  refine (F_sum A _ _ _).trans ?_
  by_cases h : j ≤ depth t
  · refine (mul_le_mul_of_nonneg_left (hc.short 0 j hj h hb) h0).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (major_large hj)) (by positivity)
    calc
      _ ≤ j * (meanBound 1 j * (j:ℝ)^2) := mul_le_mul hg1
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hg1 _) (by unfold meanBound; positivity))
        (by unfold meanBound; positivity) (by positivity)
      _ = _ := by unfold meanBound; push_cast; ring
  · refine (mul_le_mul_of_nonneg_left (hc.mean 0 j hb) h0).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ j * (132 * exp ((j:ℝ)/4)) := mul_le_mul hg1
        (mul_le_mul_of_nonneg_left (after_depth ht (lt_of_not_ge h)) (by norm_num))
        (by positivity) (by positivity)
      _ = 132 * (j:ℝ) * exp ((j:ℝ)/4) := by ring
      _ ≤ major j := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
        (le_self_pow₀ h1 (by decide : (13:ℕ) ≠ 0)) (by positivity) (by norm_num)) (by positivity)

theorem Column.mean_progression (hc : Column S t 1 n W (fun _ j => a + j)) (ht : 1 < t)
    (ha : W ∣ a) (hm : ∀ x ∈ S, (val a W x:ℝ) ≤ 2*exp t) (j : ℕ) (hj : 0 < j) :
    ∑ x ∈ S, (F A (val a W x + j):ℝ) ≤ major j * S.card := by
  by_cases h : (j:ℝ) ≤ exp t
  · have hg : Nat.gcd (a+j) W ∣ j :=
      (Nat.dvd_add_right ((Nat.gcd_dvd_right (a+j) W).trans ha)).mp (Nat.gcd_dvd_left _ _)
    have hb : Bounded S t (a+j) W := by
      intro x hx
      have he : val (a+j) W x = val a W x + j := by unfold val; omega
      rw [he,Nat.cast_add]
      exact ⟨by omega,by linarith [hm x hx]⟩
    have hval (x : ℕ) : val a W x + j = val (a+j) W x := by unfold val; omega
    simp_rw [hval]
    exact hc.mean_one A ht hj hg hb
  · have hsum : ∑ _x ∈ S, major j = major j * S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [← hsum]
    refine sum_le_sum fun x hx => ((F_bound A _).2.trans (tau_le_self _)).trans ?_
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_add]
    refine le_trans ?_ (major_large hj)
    linarith [hm x hx,le_self_pow₀ h1 (by decide : (13:ℕ) ≠ 0)]
end
end E257.Sieve

/- MeanTail257 -/
namespace E257.Sieve
open Finset Real Filter
open scoped Classical
noncomputable section
variable (A : Set ℕ) {S : Finset ℕ} {b R : ℕ}

theorem mean_tail (hb : 2 ≤ b) (m : ℕ → ℕ) (f : ℕ → ℝ)
    (hf : Summable fun j => f j * (1/(b:ℝ))^j)
    (hm : ∀ j > R, ∑ x ∈ S, (F A (m x + j):ℝ) ≤ f j * S.card) :
    (∑ x ∈ S, T A b (m x + R)) * (1/(b:ℝ))^R ≤
    (∑' k : ℕ, f (k+(R+1)) * (1/(b:ℝ))^(k+(R+1))) * S.card := by
  have h₁ := (hasSum_sum (f:=fun x k => (F A (m x+R+k+1):ℝ) * (1/(b:ℝ))^(k+1))
    (a:=fun x => T A b (m x+R)) (s:=S) (fun x _ => tail_series A hb _)).mul_right ((1/(b:ℝ))^R)
  have h₂ := (((summable_nat_add_iff (R+1)).mpr hf).hasSum).mul_right (S.card:ℝ)
  rw [← h₁.tsum_eq,← h₂.tsum_eq]
  refine h₁.summable.tsum_le_tsum (fun k => ?_) h₂.summable
  simp only [← sum_mul, mul_assoc, ← pow_add]
  have h' (x : ℕ) : m x + R + k + 1 = m x + (k+(R+1)) := by omega
  simp_rw [h',show k+1+R = k+(R+1) by omega]
  convert mul_le_mul_of_nonneg_right (hm (k+(R+1)) (by omega))
    (show 0 ≤ (1/(b:ℝ))^(k+(R+1)) by positivity) using 1
  ring

theorem major_summable (hb : 2 ≤ b) :
    Summable fun j => major j * (1/(b:ℝ))^j := by
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hh : ‖exp (1/4) * (1/(b:ℝ))‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc,mul_one,
      div_lt_iff₀ (by positivity),one_mul]
    exact (exp_lt_exp.mpr (by norm_num : (1:ℝ)/4 < 1/2)).trans_le (exp_half_le_two.trans h1)
  refine ((summable_pow_mul_geometric_of_norm_lt_one 13 hh).mul_left 40000000000000).congr ?_
  intro j
  rw [mul_pow,← exp_nat_mul,major]
  rw [show (j:ℝ)*(1/4) = j/4 by ring]
  ring

def tailPrice (b R : ℕ) := ∑' k : ℕ, major (k+(R+1)) * (1/(b:ℝ))^(k+(R+1))

theorem fix_R (b : ℕ) (D : ℤ) :
    ∃ R : ℕ, 1 ≤ R ∧ (D:ℝ) * tailPrice b R < 1/2 := by
  have h := (tendsto_sum_nat_add (fun j => major j * (1/(b:ℝ))^j)).comp
    (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun R => (D:ℝ) * tailPrice b R) atTop (nhds 0) := by
    simpa only [mul_zero,tailPrice,Function.comp_def] using h.const_mul (D:ℝ)
  exact ((eventually_ge_atTop (1:ℕ)).and (ht.eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))).exists

theorem select_offset (hb : 2 ≤ b) {D : ℤ} (hD : 0 < D)
    {u : ℕ → ℤ} (hu : ∀ m, (u m:ℝ) = D * T A b m)
    (hR : (D:ℝ)*tailPrice b R < 1/2)
    (m : ℕ → ℕ) (hm : ∀ j > R, ∑ x ∈ S, (F A (m x + j):ℝ) ≤ major j * S.card)
    (hs : S.Nonempty) {G : Finset ℕ} (hg : G ⊆ S) (hg' : (S.card:ℝ)/2 ≤ G.card) :
    ∃ x ∈ G, u (m x+R) < (b:ℤ)^R := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpos : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have h := mean_tail A hb m major (major_summable hb) hm
  change _ ≤ tailPrice b R * (S.card:ℝ) at h
  by_contra! hn
  have hsum : (G.card:ℝ) * (b:ℝ)^R ≤ (D:ℝ) * ∑ x ∈ S, T A b (m x+R) := by
    rw [mul_sum]
    refine le_trans (b:=∑ x ∈ G, (D:ℝ) * T A b (m x+R)) ?_
      (sum_le_sum_of_subset_of_nonneg hg fun x _ _ => mul_nonneg (by positivity) (T_pos A hb _))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [← hu]
    exact_mod_cast hn x hx
  have h' := mul_le_mul_of_nonneg_right hsum (show 0 ≤ (1/(b:ℝ))^R by positivity)
  rw [mul_assoc,← mul_pow,mul_one_div_cancel hb'.ne',one_pow,mul_one,mul_assoc] at h'
  have h'' := h'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_assoc] at h''
  linarith [mul_lt_mul_of_pos_right hR hpos]
end
end E257.Sieve

/- PoolPiece257 -/
namespace E257.Pool
open Finset Real Filter Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {B : Finset ℕ} {b R j m a W x : ℕ} {t η : ℝ}

/-- e is the product of the large prime set. -/
structure Piece (A : Set ℕ) (B : Finset ℕ) (R t₀ : ℕ) (η t : ℝ) (c e : ℕ) : Prop where
  start : 1 ≤ c
  stop : c ≤ R
  selected : c*e ∈ A
  large : 1 < e
  squarefree : Squarefree e
  size : e.primeFactors.card ≤ t₀
  rough : Sieve.rough (exp (η*t)) e
  clean : ∀ p : ℕ, p.Prime → p ∣ e → p ∉ B
  bound : (e:ℝ) ≤ 3*exp t

theorem get_piece {q d : ℕ} (ht : log 3 ≤ t) (ht' : 0 < t) (hη : 0 < η)
    (hj : 0 < j) (hj' : j ≤ R) (hd : d ∈ A) (hjd : ¬ d ∣ j)
    (hdq : d ∣ j*q) (hq : 0 < q) (hbig : (q:ℝ) ≤ 3*exp t)
    (hr : rough (exp (η*t)) q) (hc : clean B q) :
    ∃ c e, Piece A B R ⌈2/η⌉₊ η t c e := by
  obtain ⟨c,e,hc',he,rfl⟩ := Nat.dvd_mul.mp hdq
  have he' : 0 < e := Nat.pos_of_dvd_of_pos he hq
  have he1 : 1 < e := by
    by_contra! h
    have : e = 1 := by omega
    exact hjd (by simpa [this] using hc')
  have hub := (Nat.cast_le.mpr (Nat.le_of_dvd hq he)).trans hbig
  have her : rough (exp (η*t)) e := fun p hp hd => hr p hp (hd.trans he)
  refine ⟨c,e,Nat.pos_of_dvd_of_pos hc' hj,(Nat.le_of_dvd hj hc').trans hj',hd,he1,
    hc.1.squarefree_of_dvd he,?_,her,fun p hp hd => hc.2 p hp (hd.trans he),hub⟩
  have hlog := (rough_length he'.ne' her).trans (log_le_log (by positivity) hub)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog
  have hlen : (e.primeFactorsList.length:ℝ) ≤ 2/η := by
    apply (le_div_iff₀ hη).mpr
    apply le_of_mul_le_mul_right _ ht'
    linarith
  have hle : e.primeFactors.card ≤ e.primeFactorsList.length := List.toFinset_card_le _
  exact hle.trans (Nat.cast_le.mp (hlen.trans (Nat.le_ceil _)))

theorem one_piece (hb : 2 ≤ b) (hi : A.Infinite)
    {D : ℤ} (hD : 0 < D) {u : ℕ → ℤ} (hu : ∀ m, (u m:ℝ) = D * T A b m)
    (hs : ∀ m, u (m+1) = b*u m - D*F A (m+1)) (hR : 0 < R)
    (hprice : (D:ℝ) * tailPrice b R < 1/2) :
    ∀ᶠ t : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2 * exp (rate R*t/3) →
      ∃ c e, Piece A B R ⌈2/rate R⌉₊ (rate R) t c e := by
  obtain ⟨hη,hη'⟩ := rate_ok hR
  let W := modulus R
  have hw := mod_pos R
  filter_upwards [room R,many hw,small_cost hη hη' R,eventually_ge_atTop (log 3)]
    with t ht hmany hcost hlog
  intro B hB
  obtain ⟨ht,hroom,hdepth,hlarge⟩ := ht
  let a := start t W
  have ha : W ∣ a := dvd_mul_right _ _
  let f : Fin 1 → ℕ → ℕ := fun _ j => a+j
  let S := sifted t 1 (num t W) W f
  have hc : Column S t 1 (num t W) W f :=
    make_column ht (by decide) hw hroom hmany f
  have hm (x) (hx : x ∈ S) := progression hw t (mem_range.mp (hc.sub hx))
  have hbnd (j : ℕ) (hj : j ∈ Icc 1 R) : Bounded S t (a+j) W := by
    intro x hx
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    have h1 : val (a+j) W x = val a W x + j := by unfold Sieve.val; omega
    rw [h1,Nat.cast_add]
    have h2 : (val a W x:ℝ) ≤ 2*exp t := (hm x hx).2
    exact ⟨by omega,by linarith [show (j:ℝ) ≤ R from Nat.cast_le.mpr hj']⟩
  have hr (j : ℕ) (hj : j ∈ Icc 1 R) (x) (hx : x ∈ S) :
      rough (exp (rate R*t)) (quotient (a+j) W x) := by
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [← rate_cut hdepth]
    exact hc.rough_at ht (by decide) hw hdepth mod_small 0 hj hj' hx (exact_factors ha hj hj' x).2
  have hkeep := keep_half (B:=B) hc.classes (exp_pos _).le hw (one_le_exp (show 0 ≤ rate R*t by
    have : 0 < t := zero_lt_one.trans ht
    positivity)) (Icc 1 R) (fun j => a+j) hbnd hr (by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcost B hB)
  obtain ⟨x,hx,hsmall⟩ := select_offset A hb hD hu hprice (val a W)
    (fun j hj => hc.mean_progression A ht ha (fun x hx => (hm x hx).2) j (by omega))
    hc.classes.nonempty (filter_subset _ _) hkeep
  obtain ⟨hx,hclean⟩ := mem_filter.mp hx
  have hmpos : 0 < val a W x := Nat.cast_pos.mp ((exp_pos _).trans (hm x hx).1)
  obtain ⟨j,hj,hj',d,hd,hdiv,hnd⟩ := surplus A hb hi hD hu hs hmpos hsmall
  have he : val a W x+j = j*quotient (a+j) W x := by
    rw [show val a W x+j = val (a+j) W x by unfold Sieve.val; omega]
    conv_lhs => rw [val_factor,(exact_factors ha hj hj' x).1]
  rw [he] at hdiv
  have hj0 := mem_Icc.mpr ⟨hj,hj'⟩
  have hq := (hbnd j hj0).quots x hx
  rw [sq_sqrt (by positivity)] at hq
  exact get_piece hlog (zero_lt_one.trans ht) hη hj hj' hd hnd hdiv hq.1 hq.2
    (hr j hj0 x hx) (hclean j hj0)
end
end E257.Pool

/- PoolGreedy257 -/
namespace E257.Pool
open Finset Real Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {B : Finset ℕ} {b R t₀ n : ℕ} {t η : ℝ}

def Separated (E : Finset ℕ) :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Nat.Coprime e f

theorem greedy (h : ∀ C : Finset ℕ, (C.card:ℝ) ≤ 2*exp (η*t/3) →
    ∃ c e, Piece A C R t₀ η t c e) (hb : (B.card:ℝ) ≤ exp (η*t/3))
    (hn : (n:ℝ)*t₀ ≤ exp (η*t/3)) :
    ∃ E : Finset ℕ, E.card = n ∧ (∀ e ∈ E, ∃ c, Piece A B R t₀ η t c e) ∧ Separated E := by
  induction n with
  | zero => exact ⟨∅,by simp [Separated]⟩
  | succ n ih =>
    push_cast at hn
    obtain ⟨E,hE,hpiece,hsep⟩ := ih (by linarith [Nat.cast_nonneg (α:=ℝ) t₀])
    let C := B ∪ E.biUnion Nat.primeFactors
    have hsz : (C.card:ℝ) ≤ 2*exp (η*t/3) := by
      have h1 : C.card ≤ B.card + n*t₀ := by
        refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
        refine card_biUnion_le.trans (le_trans
          (sum_le_sum (g:=fun _ => t₀) (fun e he => ?_)) ?_)
        · obtain ⟨c,hc⟩ := hpiece e he
          exact hc.size
        · simp [hE]
      have h2 := Nat.cast_le (α:=ℝ) |>.mpr h1
      push_cast at h2
      linarith [Nat.cast_nonneg (α:=ℝ) t₀]
    obtain ⟨c,e,he⟩ := h C hsz
    have hcop (f) (hf : f ∈ E) : Nat.Coprime e f := by
      apply Nat.coprime_of_dvd
      intro p hp hpe hpf
      obtain ⟨d,hd⟩ := hpiece f hf
      exact he.clean p hp hpe (mem_union_right _ (mem_biUnion.mpr ⟨f,hf,
        Nat.mem_primeFactors.mpr ⟨hp,hpf,by have := hd.large; omega⟩⟩))
    have hne : e ∉ E := fun he' => he.large.ne' ((Nat.coprime_self e).mp (hcop e he'))
    refine ⟨insert e E,by rw [card_insert_of_notMem hne,hE],?_,?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨c,{he with clean := fun p hp hpe hpb => he.clean p hp hpe (mem_union_left _ hpb)}⟩
      · exact hpiece f hf
    · intro f hf g hg hfg
      rcases mem_insert.mp hf with rfl|hfE <;> rcases mem_insert.mp hg with rfl|hg
      · contradiction
      · exact hcop g hg
      · exact (hcop f hfE).symm
      · exact hsep f hfE g hg hfg

theorem common (hR : 0 < R) (h : ∀ C : Finset ℕ, (C.card:ℝ) ≤ 2*exp (η*t/3) →
    ∃ c e, Piece A C R t₀ η t c e) (hb : (B.card:ℝ) ≤ exp (η*t/3))
    (hn : ((R*n:ℕ):ℝ)*t₀ ≤ exp (η*t/3)) :
    ∃ c ∈ Icc 1 R, ∃ E : Finset ℕ, n ≤ E.card ∧
      (∀ e ∈ E, Piece A B R t₀ η t c e) ∧ Separated E := by
  obtain ⟨E,hE,hpiece,hsep⟩ := greedy h hb hn
  choose! f hf using hpiece
  have hmap (e) (he : e ∈ E) : f e ∈ Icc 1 R :=
    mem_Icc.mpr ⟨(hf e he).start,(hf e he).stop⟩
  obtain ⟨c,hc,hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmap
    (nonempty_Icc.mpr hR) (n:=n) (by rw [hE,Nat.card_Icc,Nat.add_sub_cancel])
  refine ⟨c,hc,E.filter (fun e => f e = c),hcard,?_,?_⟩
  · intro e he
    obtain ⟨heE,rfl⟩ := mem_filter.mp he
    exact hf e heE
  · exact fun e he g hg => hsep e (mem_filter.mp he).1 g (mem_filter.mp hg).1

theorem ample (hη : 0 < η) (R t₀ : ℕ) :
    ∀ᶠ t : ℝ in atTop, ((R*⌈exp (η*t/4)⌉₊:ℕ):ℝ)*t₀ ≤ exp (η*t/3) := by
  have h : Tendsto (fun t : ℝ => exp ((η/12)*t)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity : (0:ℝ)<η/12))
  filter_upwards [h.eventually (eventually_ge_atTop (2*R*t₀:ℝ)),eventually_ge_atTop (0:ℝ)]
    with t ht ht'
  have h1 := one_le_exp (show 0 ≤ η*t/4 by positivity)
  have h2 : (⌈exp (η*t/4)⌉₊:ℝ) ≤ 2*exp (η*t/4) :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith)
  push_cast
  calc
    _ ≤ (R:ℝ)*(2*exp (η*t/4))*t₀ := by gcongr
    _ = 2*R*t₀*exp (η*t/4) := by ring
    _ ≤ exp (η/12*t)*exp (η*t/4) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring
end
end E257.Pool

/- SupplyLemma257 -/
namespace E257.Pool
open Finset Real Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {b R t₀ : ℕ} {η : ℝ}

/-- Prime sets are stored by their squarefree products e. -/
def Abundant (A : Set ℕ) (R t₀ : ℕ) (η : ℝ) :=
  ∀ᶠ M : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ M^(η/3) →
    ∃ c ∈ Icc 1 R, ∃ E : Finset ℕ, M^(η/4) ≤ E.card ∧
      (∀ e ∈ E, Piece A B R t₀ η (log M) c e) ∧ Separated E

theorem abundant (hb : 2 ≤ b) (hi : A.Infinite) (hq : ¬ Irrational (S A b)) :
    ∃ R t₀ : ℕ, ∃ η : ℝ, 0 < R ∧ 0 < t₀ ∧ 0 < η ∧ Abundant A R t₀ η := by
  obtain ⟨D,hD,u,hu,hs⟩ := integer_tails A hb hq
  obtain ⟨R,hR,hr⟩ := Sieve.fix_R b D
  have hη := (rate_ok hR).1
  let t₀ := ⌈2/rate R⌉₊
  refine ⟨R,t₀,rate R,hR,Nat.ceil_pos.mpr (by positivity),hη,?_⟩
  unfold Abundant
  filter_upwards [tendsto_log_atTop.eventually (one_piece hb hi hD hu hs hR hr),
    tendsto_log_atTop.eventually (ample hη R t₀),eventually_gt_atTop (0:ℝ)] with M h1 h2 hM
  intro B hB
  rw [Real.rpow_def_of_pos hM,show log M * (rate R/3) = rate R*log M/3 by ring] at hB
  obtain ⟨c,hc,E,hE,hpiece,hsep⟩ := common hR h1 hB h2
  refine ⟨c,hc,E,?_,hpiece,hsep⟩
  rw [Real.rpow_def_of_pos hM,show log M * (rate R/4) = rate R*log M/4 by ring]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hE)

/-- Lemma 4 stated directly with finite sets of primes. -/
theorem disjoint_witnesses (hb : 2 ≤ b) (hi : A.Infinite) (hq : ¬ Irrational (S A b)) :
    ∃ R t₀ : ℕ, ∃ η : ℝ, 0 < R ∧ 0 < t₀ ∧ 0 < η ∧
      ∀ᶠ M : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ M^(η/3) →
        ∃ c ∈ Icc 1 R, ∃ V : Finset (Finset ℕ), M^(η/4) ≤ V.card ∧
          (∀ v ∈ V, v.Nonempty ∧ v.card ≤ t₀ ∧ (c * ∏ p ∈ v, p) ∈ A ∧
            ∀ p ∈ v, Nat.Prime p ∧ p ∉ B ∧ M^η < p ∧ (p:ℝ) ≤ 3*M) ∧
          ∀ v ∈ V, ∀ w ∈ V, v ≠ w → Disjoint v w := by
  obtain ⟨R,t₀,η,hr,ht,hη,hA⟩ := abundant hb hi hq
  refine ⟨R,t₀,η,hr,ht,hη,?_⟩
  unfold Abundant at hA
  filter_upwards [hA,eventually_gt_atTop (0:ℝ)] with M hm hM
  intro B hB
  obtain ⟨c,hc,E,hE,hpiece,hsep⟩ := hm B hB
  have prod (e) (he : e ∈ E) := Nat.prod_primeFactors_of_squarefree (hpiece e he).squarefree
  have hinj : Set.InjOn Nat.primeFactors (E : Set ℕ) := by
    intro e he f hf h
    simpa only [prod e he,prod f hf] using congrArg (fun v : Finset ℕ => ∏ p ∈ v, p) h
  refine ⟨c,hc,E.image Nat.primeFactors,by rwa [card_image_of_injOn hinj],?_,?_⟩
  · intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    have h := hpiece e he
    refine ⟨Nat.nonempty_primeFactors.mpr h.large,h.size,by rw [prod e he]; exact h.selected,?_⟩
    intro p hp
    obtain ⟨hp',hd,hne⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hp',h.clean p hp' hd,?_,?_⟩
    · rw [Real.rpow_def_of_pos hM,mul_comm]
      exact h.rough p hp' hd
    · simpa only [exp_log hM] using (Nat.cast_le.mpr
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)).trans h.bound
  · intro v hv w hw hne
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
    have h := hsep e he f hf (fun heq => hne (congrArg _ heq))
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left hd) (Nat.mem_primeFactors.mp hp').2.1
end
end E257.Pool
