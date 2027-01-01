module

public import LargeBases.Divisors

@[expose] public section

/- Adapted from Patterns.Witness and Patterns.Sifting by twinheterodox,
   based on C. M. Hong, 26 December 2026, Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
namespace E257.Pool
open Finset Real Filter Sieve
noncomputable section
variable {R W j a x : ℕ} {t η : ℝ}
def num (t : ℝ) (W : ℕ) := ⌊exp t / W⌋₊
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

namespace E257.Sieve
open Finset Real
noncomputable section
variable {T : ℝ} {N J k l : ℕ} {R : Rules}

/-- The density cost is linear in the depth per band, even though the
    separate error estimate allows a quadratic cost per band. -/
theorem Admiss.sharp (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    exp (-(l:ℝ)*(128*N*J)) ≤ mass R (chain T N J k l) := by
  induction l generalizing k with
  | zero => simp [chain,mass,avoid,mods]
  | succ l ih =>
    have hy : k ≤ 2*J := by omega
    have hv := ih (k:=k+1) (by omega) (by omega)
    have hm : exp (-(128*(N:ℝ)*J)) ≤ (block T N J k).dens R := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (lower_prod
        (Band.probs (hr.block_valid ht hn hJ hk hy)))
      have h : (k:ℝ) ≤ 2*J := by exact_mod_cast hy
      linarith [hr.load_le ht hn hJ hk hy,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N)]
    rw [chain,mass_cons,Nat.cast_succ,show -((l:ℝ)+1)*(128*N*J) =
      -(128*(N:ℝ)*J) + -(l:ℝ)*(128*N*J) by ring,Real.exp_add]
    exact mul_le_mul hm hv (exp_pos _).le ((exp_pos _).le.trans hm)
end
end E257.Sieve

namespace LargeBases
open E257 E257.Sieve E257.Pool Real Finset Filter
noncomputable section
open scoped Classical

def rate (j : ℕ) : ℝ := 1 / (800000 * (j:ℝ)^4)
def count (j : ℕ) : ℕ := 1600000 * j^4
def density (T : ℝ) := exp (T - 11000000 * (log T)^2)
def forms (s : Bool → ℕ) (J : ℕ) (i : Fin 4) (j : ℕ) :=
  s (decide (i.val % 2 = 0)) + if i.val < 2 then j else J
def lane (b : Bool) : Fin 4 := if b then 0 else 1
def mark (b : Bool) : Fin 4 := if b then 2 else 3

variable {H J W j k n : ℕ} {s : Bool → ℕ} {T : ℝ} {S : Finset ℕ}

@[simp] theorem lane_eq (s : Bool → ℕ) (J j : ℕ) (b : Bool) :
    forms s J (lane b) j = s b + j := by cases b <;> rfl
@[simp] theorem mark_eq (s : Bool → ℕ) (J j : ℕ) (b : Bool) :
    forms s J (mark b) j = s b + J := by cases b <;> rfl

theorem rate_pos (hj : 0 < j) : 0 < rate j := by unfold rate; positivity

theorem count_mono (h : j ≤ k) : count j ≤ count k := by unfold count; gcongr

theorem rises (hj : 0 < j) : Tendsto (fun T : ℝ => exp (rate j*T)) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (rate_pos hj))

theorem rate_eq (hj : j ≤ depth T) :
    Z T 4 (depth T) j = exp (rate j*T) := by
  rw [Z,cut,divisor_low hj,rate]
  congr 1
  norm_num
  ring

structure Ready (s : Bool → ℕ) (W H : ℕ) (T : ℝ) : Prop where
  high : 2 < T
  hlog : 1 ≤ log T
  room : Room T 4 (depth T)
  deep : H ≤ depth T
  shifts : ∀ b, (s b:ℝ) ≤ exp T
  size : (H:ℝ) ≤ exp T
  width : exp (98*T/100) ≤ num T W
  loss : 16*(W:ℝ) ≤ exp ((log T)^2)
  cost : ((2*H:ℕ):ℝ) * badCost ∅ (exp (rate H*T)) (√(3*exp T)) (exp (-3*T/4)) ≤ 1/2

theorem ready (hw : 0 < W) (hh : 0 < H) (s : Bool → ℕ) :
    ∀ᶠ T : ℝ in atTop, Ready s W H T := by
  have hr : rate H ≤ 1 := by
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hh
    unfold rate
    apply div_le_self zero_le_one
    linarith [one_le_pow₀ h1 (n:=4)]
  filter_upwards [Pool.room H,regular (by norm_num : (0:ℝ)<1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_ge_atTop ((4:ℕ):ℝ)),
    eventually_gt_atTop (2:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (s true:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (s false:ℝ)),
    eventually_ge_atTop (16*(W:ℝ)),many hw,small_cost (rate_pos hh) hr (2*H)]
    with T h1 h2 h3 ht hl ha hb hw' hn hc
  refine ⟨ht,hl,(h2.2 4 (by decide) h3).1,h1.2.2.1,?_,h1.2.2.2,hn,?_,
    hc ∅ (by simp; positivity)⟩
  · rintro (_|_) <;> assumption
  · exact hw'.trans ((exp_log (by linarith : 0 < T)).symm.le.trans
      (exp_le_exp.mpr (by nlinarith)))

theorem Ready.mass_bound (h : Ready s W H T) (hw : 0 < W) (J : ℕ) :
    4*density T ≤ ((sifted T 4 (num T W) W (forms s J)).card:ℝ) := by
  have ht := h.high
  have hd := depth_pos (by linarith : 1 < T)
  have ha := rules_admissible (by linarith : 0 < T) (by decide : 0 < 4) hd W (forms s J)
  have hs := (residue_sieve ha (by decide) hd h.room h.width).1
  have hm := ha.sharp (l:=2*depth T) (by linarith) (by decide) hd
    (by decide : 0 < 1) (by omega)
  have hlog := h.hlog
  have hc : (depth T:ℝ) ≤ 101*log T := by
    have hl := Nat.ceil_lt_add_one (show 0 ≤ 100*log T by linarith)
    unfold depth
    linarith
  have he : exp (-(10999999:ℝ)*(log T)^2) ≤
      mass (rules T 4 (depth T) W (forms s J)) (bands T 4 (depth T)) := by
    refine (exp_le_exp.mpr ?_).trans hm
    push_cast
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (depth T)) hc 2]
  have hp : (0:ℝ) < W := by exact_mod_cast hw
  have hlen : (1:ℝ) ≤ num T W := (one_le_exp (by linarith)).trans h.width
  have h2 : exp T < ((num T W:ℝ)+1)*W := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h3 : 8 * exp (T - (log T)^2) ≤ (num T W:ℝ) := by
    rw [exp_sub,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left h.loss (Nat.cast_nonneg (α:=ℝ) (num T W)),
      mul_le_mul_of_nonneg_right hlen hp.le]
  have h4 := (mul_le_mul h3 he (exp_pos _).le (Nat.cast_nonneg _)).trans hs
  rw [mul_assoc,← exp_add,show T-(log T)^2+ -10999999*(log T)^2 =
    T - 11000000*(log T)^2 by ring] at h4
  unfold density sifted
  linarith

def grain (j : ℕ) := (j+2)^(Nat.sqrt (3*j)+5)
def scale (j : ℕ) := (j+2)^(Nat.sqrt (3*j)+6)
theorem scale_eq (j : ℕ) : scale j = grain j * (j+2) := by
  unfold scale grain
  exact pow_succ _ _
theorem grain_le (j : ℕ) : grain j ≤ scale j := by
  rw [scale_eq]
  exact Nat.le_mul_of_pos_right _ (by omega)
theorem scale_mono {j k} (h : j ≤ k) : scale j ≤ scale k := by
  unfold scale
  exact (Nat.pow_le_pow_left (by omega : j+2 ≤ k+2) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right
      (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left _ h)) _))

structure Grid (s : Bool → ℕ) (W H : ℕ) : Prop where
  pos : 0 < W
  through : ∀ p : ℕ, p.Prime → p ≤ 8*H → p ∣ W
  free : ∀ b j, 0 < j → j ≤ H → ∀ x, Nat.Coprime (quotient (s b+j) W x) W
  late : ∀ b j, H < j → Nat.gcd (s b+j) W ≤ scale j

structure Trial (s : Bool → ℕ) (W H J : ℕ) (T : ℝ) (S : Finset ℕ) : Prop where
  grid : Grid s W H
  ready : Ready s W H T
  column : Column S T 4 (num T W) W (forms s J)
  mass : 4*density T ≤ (S.card:ℝ)

theorem Grid.trial (hg : Grid s W H) (hh : 0 < H) (J : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ S, Trial s W H J T S := by
  filter_upwards [ready hg.pos hh s] with T hr
  have hh' := hr.high
  exact ⟨_,hg,hr,make_column (by linarith) (by decide) hg.pos hr.room hr.width (forms s J),
    hr.mass_bound hg.pos J⟩

def cutAt (s : Bool → ℕ) (W x : ℕ) (b : Bool) := val (s b) W x
def part (s : Bool → ℕ) (W j : ℕ) (b : Bool) := Nat.gcd (s b+j) W
def rest (s : Bool → ℕ) (W j x : ℕ) (b : Bool) := quotient (s b+j) W x

theorem split_at (s : Bool → ℕ) (W j x : ℕ) (b : Bool) :
    cutAt s W x b + j = part s W j b * rest s W j x b := by
  change val (s b) W x + j = Nat.gcd (s b+j) W * quotient (s b+j) W x
  rw [← val_factor]
  unfold Sieve.val
  omega

variable {x : ℕ}
theorem Trial.cuts (h : Trial s W H J T S) (hx : x ∈ S) (b : Bool) :
    (cutAt s W x b:ℝ) ≤ 2*exp T := by
  have hp := h.grid.pos
  have hu : (x:ℝ) ≤ exp T / W :=
    (Nat.cast_le.mpr (mem_range.mp (h.column.sub hx)).le).trans (Nat.floor_le (by positivity))
  have hd := (le_div_iff₀ (by positivity : 0 < (W:ℝ))).mp hu
  unfold cutAt Sieve.val
  push_cast
  linarith [h.ready.shifts b]

theorem Trial.bounded (h : Trial s W H J T S) (b : Bool)
    (hj : 0 < j) (hj' : (j:ℝ) ≤ exp T) : Bounded S T (s b+j) W := by
  intro x hx
  rw [show val (s b+j) W x = cutAt s W x b+j by unfold cutAt Sieve.val; omega,Nat.cast_add]
  exact ⟨by omega,by linarith [h.cuts hx b]⟩

theorem Trial.cof_aux (h : Trial s W H J T S) (hx : x ∈ S) (b : Bool)
    (hj : 0 < j) (hj' : j ≤ H) (hk : 0 < k)
    (hr : rough (exp (rate k*T)) (rest s W j x b)) :
    Cof (exp (rate k*T)) (count k) (rest s W j x b) := by
  obtain ⟨hp,hu⟩ := (h.bounded b hj ((Nat.cast_le.mpr hj').trans h.ready.size)).quots x hx
  rw [sq_sqrt (by positivity)] at hu
  have ht := h.ready.high
  have hlog : log (rest s W j x b:ℝ) ≤ 2*T := by
    apply (Real.log_le_iff_le_exp (by unfold rest; positivity)).mpr
    rw [two_mul,exp_add]
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp T]) (exp_pos _).le)
  refine ⟨hp,hr,?_⟩
  have hl := (rough_length hp.ne' hr).trans hlog
  apply Nat.cast_le (α:=ℝ) |>.mp
  unfold count Ω
  push_cast
  unfold rate at hl
  field_simp at hl
  unfold rest
  linarith

theorem Trial.cof (h : Trial s W H J T S) (hx : x ∈ S) (b : Bool)
    (hj : 0 < j) (hjk : j ≤ k) (hk : k ≤ H) :
    Cof (exp (rate k*T)) (count k) (rest s W j x b) := by
  have hd := h.ready.high
  have he := h.column.rough_at (by linarith) (by decide) h.grid.pos (hk.trans h.ready.deep)
    (fun p hp hle => h.grid.through _ hp (hle.trans (Nat.mul_le_mul_left _ hk)))
    (lane b) hj hjk hx
  rw [lane_eq,rate_eq (hk.trans h.ready.deep)] at he
  exact h.cof_aux hx b hj (hjk.trans hk) (hj.trans_le hjk)
    (he (h.grid.free b j hj (hjk.trans hk) x))

theorem Trial.center (h : Trial s W H J T S) (hx : x ∈ S) (b : Bool)
    (hj : 0 < J) (hj' : J ≤ H) :
    Cof (exp (rate 1*T)) (count 1) (rest s W J x b) := by
  have hd := h.ready.high
  have hk : 1 ≤ H := hj.trans_le hj'
  have he := h.column.rough_at (by linarith) (by decide) h.grid.pos (hk.trans h.ready.deep)
    (fun p hp hle => h.grid.through _ hp (hle.trans (Nat.mul_le_mul_left _ hk)))
    (mark b) (by decide : 0 < 1) le_rfl hx
  rw [mark_eq,rate_eq (hk.trans h.ready.deep)] at he
  exact h.cof_aux hx b hj hj' (by decide) (he (h.grid.free b J hj hj' x))

def Clean (s : Bool → ℕ) (W H x : ℕ) :=
  ∀ b j, 0 < j → j ≤ H → Squarefree (rest s W j x b)

theorem Trial.clean (h : Trial s W H J T S) (hh : 0 < H) :
    (S.card:ℝ)/2 ≤ ((S.filter (Clean s W H)).card:ℝ) := by
  let I := (univ : Finset Bool) ×ˢ Icc 1 H
  let f (i : Bool × ℕ) := s i.1 + i.2
  have hc : I.card = 2*H := by simp [I]
  have ht := h.ready.high
  have hr := rate_pos hh
  have he := keep_half (T:=T) (B:=∅) h.column.classes (exp_pos _).le h.grid.pos
    (one_le_exp (show 0 ≤ rate H*T by positivity)) I f
    (by
      intro i hi
      obtain ⟨hp,hl⟩ := mem_Icc.mp (mem_product.mp hi).2
      exact h.bounded i.1 hp ((Nat.cast_le.mpr hl).trans h.ready.size))
    (by
      intro i hi x hx
      obtain ⟨hp,hl⟩ := mem_Icc.mp (mem_product.mp hi).2
      exact (h.cof hx i.1 hp hl le_rfl).rough)
    (by rw [hc]; exact h.ready.cost)
  apply he.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hf⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun b j hj hj' => (hf (b,j) (mem_product.mpr
    ⟨mem_univ _,mem_Icc.mpr ⟨hj,hj'⟩⟩)).1⟩
end
end LargeBases
