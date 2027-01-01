module
public import LargeBases.Sampling

@[expose] public section
namespace LargeBases
open E257 E257.Sieve Real Finset Filter
noncomputable section
open scoped Classical

/- Divisor estimates adapted from Patterns.Uniform. -/
theorem log_bound : ∀ᶠ j : ℕ in atTop, 2 ≤ j ∧ log ((j:ℝ)+2) ≤ (1/2000)*√((j:ℝ)+2) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).def
    (by norm_num : (0:ℝ)<1/2000))] with j hj h
  simp only [Real.norm_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ j+2)),
    Real.norm_of_nonneg (sqrt_nonneg _),← Real.sqrt_eq_rpow] at h
  exact ⟨hj,h⟩

theorem depth_exp {t : ℝ} {j : ℕ} (ht : 1 < t) (hj : depth t < j) :
    t^2 ≤ exp ((j:ℝ)/16) := by
  have h : 100*log t ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj.le)
  rw [← exp_log (show 0 < t^2 by positivity),log_pow]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem tau_sum {a W : ℕ} (S : Finset ℕ) :
    ∑ x ∈ S, tau (val a W x) ≤ tau (Nat.gcd a W) * ∑ x ∈ S, tau (quotient a W x) := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  conv_lhs => rw [val_factor]
  exact tau_mul _ _


theorem scale_late : ∀ᶠ j : ℕ in atTop, (scale j:ℝ) ≤ exp ((j:ℝ)/80) := by
  filter_upwards [log_bound] with j h
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h.1
  have he : (Nat.sqrt (3*j):ℝ)^2 ≤ 3*j := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le (3*j)
  have hs := sq_sqrt (by positivity : (0:ℝ) ≤ j+2)
  have hp := sqrt_nonneg ((j:ℝ)+2)
  have hc : (Nat.sqrt (3*j):ℝ) + 6 ≤ 5*√((j:ℝ)+2) := by
    have : (Nat.sqrt (3*j):ℝ) ≤ 2*√((j:ℝ)+2) := by nlinarith
    nlinarith
  unfold scale
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow,log_exp]
  push_cast
  refine (mul_le_mul hc h.2 (log_nonneg (by linarith)) (by positivity)).trans ?_
  nlinarith

def major (j : ℕ) : ℝ := 10^18 * (scale j:ℝ)^5 * exp ((j:ℝ)/16)
def discounted (j : ℕ) := major j / exp ((j:ℝ)/4)
theorem discounted_nn (j) : 0 ≤ discounted j := by unfold discounted major; positivity
theorem discounted_sum : Summable discounted := by
  apply Summable.of_norm_bounded_eventually
    ((summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (by norm_num : (-1/8:ℝ) < 0))).mul_left (10^18))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [scale_late] with j hj
  rw [Real.norm_of_nonneg (discounted_nn _),discounted,major,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) hj 5) (by positivity)) (exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
  exact le_of_eq (by push_cast; ring_nf)

def budget := 8 * ((∑' j, discounted j)+1)
theorem budget_pos : 0 < budget := by
  have : 0 ≤ ∑' j, discounted j := tsum_nonneg discounted_nn
  unfold budget
  linarith

variable {H J W j n : ℕ} {s : Bool → ℕ} {T : ℝ} {S : Finset ℕ}

theorem scale_low (j : ℕ) : (j:ℝ) + 2 ≤ scale j ∧ 1 ≤ (scale j:ℝ) := by
  have h := Nat.le_self_pow (show Nat.sqrt (3*j)+6 ≠ 0 by omega) (j+2)
  have he : (j:ℝ) + 2 ≤ scale j := by unfold scale; exact_mod_cast h
  exact ⟨he,by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩

theorem major_base (j : ℕ) : meanBound 4 j ≤ 10^18 * (scale j:ℝ)^2 := by
  have he : (j:ℝ)^5 ≤ scale j := by
    unfold scale
    push_cast
    exact (pow_le_pow_left₀ (by positivity) (by linarith : (j:ℝ) ≤ j+2) 5).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by omega))
  unfold meanBound
  rw [show (j:ℝ)^10 = ((j:ℝ)^5)^2 by ring]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) he 2) (by positivity) (by positivity)
  norm_num

theorem major_polynomial (j : ℕ) : (scale j:ℝ)^3 * meanBound 4 j ≤ major j := by
  apply (mul_le_mul_of_nonneg_left (major_base j) (by positivity : 0 ≤ (scale j:ℝ)^3)).trans
  unfold major
  rw [show (scale j:ℝ)^3 * (10^18 * (scale j:ℝ)^2) = 10^18 * (scale j:ℝ)^5 by ring]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

theorem major_exponential (j : ℕ) : (scale j:ℝ) * (132 * exp ((j:ℝ)/16)) ≤ major j := by
  unfold major
  rw [← mul_assoc,mul_comm _ (132:ℝ)]
  have he := (scale_low j).2
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
    (le_self_pow₀ he (by decide : (5:ℕ) ≠ 0)) (by positivity) (by positivity)) (exp_pos _).le

def cost (s : Bool → ℕ) (W H j x : ℕ) (b : Bool) : ℝ :=
  if j ≤ H then (scale j:ℝ) * tau (rest s W j x b) else tau (cutAt s W x b+j)

theorem cost_nn (s : Bool → ℕ) (W H j x : ℕ) (b : Bool) : 0 ≤ cost s W H j x b := by
  unfold cost tau
  split <;> positivity

theorem Trial.mean (h : Trial s W H J T S) (b : Bool) (hj : 0 < j) :
    ∑ x ∈ S, cost s W H j x b ≤ major j * S.card := by
  have hp := (scale_low j).2
  have h0 : 0 ≤ (S.card:ℝ) := by positivity
  have he := major_polynomial j
  by_cases hx : j ≤ H
  · simp only [cost,ite_eq_left hx,rest,← mul_sum]
    have hm := h.column.exact_short (lane b) j hj (hx.trans h.ready.deep)
    rw [lane_eq] at hm
    refine (mul_le_mul_of_nonneg_left
      (hm (h.bounded b hj ((Nat.cast_le.mpr hx).trans h.ready.size)) (fun x _ => h.grid.free b j hj hx x))
      (by positivity : 0 ≤ (scale j:ℝ))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0)) (by unfold meanBound; positivity)).trans he) h0
  simp only [cost,ite_eq_right hx]
  by_cases hj' : (j:ℝ) ≤ exp T
  · have eq (x) : cutAt s W x b + j = val (s b+j) W x := by unfold cutAt Sieve.val; omega
    simp_rw [eq]
    have hg := (tau_le_self _).trans (Nat.cast_le.mpr (h.grid.late b j (lt_of_not_ge hx)))
    have hn : 0 ≤ tau (Nat.gcd (s b+j) W) := by unfold tau; positivity
    have hb := h.bounded b hj hj'
    refine (tau_sum S).trans ?_
    by_cases hd : j ≤ depth T
    · have hl := h.column.short (lane b) j hj hd
      rw [lane_eq] at hl
      refine (mul_le_mul_of_nonneg_left (hl hb) hn).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ he) h0
      rw [show (scale j:ℝ)^3 * meanBound 4 j =
        (scale j:ℝ) * (meanBound 4 j * (scale j:ℝ)^2) by ring]
      have : 0 ≤ meanBound 4 j := by unfold meanBound; positivity
      gcongr
    · have hl := h.column.mean (lane b) j
      rw [lane_eq] at hl
      refine (mul_le_mul_of_nonneg_left (hl hb) hn).trans ?_
      rw [← mul_assoc]
      have ht := h.ready.high
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (major_exponential j)) h0
      exact mul_le_mul hg (mul_le_mul_of_nonneg_left
        (depth_exp (by linarith) (lt_of_not_ge hd)) (by norm_num)) (by positivity) (by positivity)
  · have hs : ∑ _x ∈ S, major j = major j * S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [← hs]
    refine sum_le_sum fun x hx => (tau_le_self _).trans ?_
    rw [Nat.cast_add]
    have hu := h.cuts hx b
    refine le_trans ?_ (major_exponential j)
    nlinarith [(scale_low j).1,one_le_exp (by positivity : 0 ≤ (j:ℝ)/16)]

def Good (s : Bool → ℕ) (W H x : ℕ) : Prop :=
  Clean s W H x ∧ ∀ b j, 0 < j → cost s W H j x b ≤ budget * exp ((j:ℝ)/4)

def bad (S : Finset ℕ) (s : Bool → ℕ) (W H : ℕ) (b : Bool) :=
  S.filter (fun x => ∃ j : ℕ, 0 < j ∧ budget * exp ((j:ℝ)/4) < cost s W H j x b)

theorem Trial.bad (h : Trial s W H J T S) (b : Bool) :
    ((LargeBases.bad S s W H b).card:ℝ) ≤ S.card / 8 := by
  let B := LargeBases.bad S s W H b
  let event (j : ℕ) := S.filter fun x => budget * exp ((j:ℝ)/4) < cost s W H j x b
  have he (x : B) : ∃ j : ℕ, 0 < j ∧ budget * exp ((j:ℝ)/4) < cost s W H j x b :=
    (mem_filter.mp x.property).2
  choose f hf using he
  let I := B.attach.image f
  have hsub : B ⊆ I.biUnion event := by
    intro x hx
    let y : B := ⟨x,hx⟩
    exact mem_biUnion.mpr ⟨f y,mem_image.mpr ⟨y,mem_attach _ _,rfl⟩,
      mem_filter.mpr ⟨(mem_filter.mp hx).1,(hf y).2⟩⟩
  have hp := budget_pos
  have hc (j) (hj : j ∈ I) :
      ((event j).card:ℝ) ≤ discounted j / budget * S.card := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    have hl : ∑ _x ∈ event (f y), budget * exp ((f y:ℝ)/4) ≤ major (f y)*S.card := by
      refine le_trans (b:=∑ x ∈ event (f y), cost s W H (f y) x b)
        (sum_le_sum fun x hx => (mem_filter.mp hx).2.le) ?_
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun x _ _ => cost_nn _ _ _ _ _ _)).trans (h.mean b (hf y).1)
    rw [sum_const,nsmul_eq_mul] at hl
    unfold discounted
    field_simp
    linarith
  have he' := sum_event (S:=S) event (fun j => discounted j / budget) hc
  have hm : (∑ j ∈ I, discounted j / budget) ≤ 1/8 := by
    simp_rw [div_eq_mul_inv _ budget]
    rw [← sum_mul,← div_eq_mul_inv]
    apply (div_le_iff₀ hp).mpr
    unfold budget
    linarith [discounted_sum.sum_le_tsum I (fun i _ => discounted_nn i)]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (he'.trans ((mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq (by ring)))

theorem Trial.good (h : Trial s W H J T S) (hh : 0 < H) :
    density T ≤ ((S.filter (Good s W H)).card:ℝ) := by
  let B := LargeBases.bad S s W H
  let G := S.filter (Good s W H)
  have hsub : S.filter (Clean s W H) ⊆ G ∪ (B true ∪ B false) := by
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    by_cases hg : Good s W H x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hg⟩)
    have he : ¬ ∀ b j, 0 < j → cost s W H j x b ≤ budget * exp ((j:ℝ)/4) :=
      fun he => hg ⟨hc,he⟩
    push Not at he
    obtain ⟨b,j,hj,he⟩ := he
    have hb : x ∈ B b := mem_filter.mpr ⟨hx,j,hj,he⟩
    exact mem_union_right _ (by cases b; exact mem_union_right _ hb; exact mem_union_left _ hb)
  have hl : ((S.filter (Clean s W H)).card:ℝ) ≤ G.card + ((B true).card + ((B false).card:ℝ)) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  change density T ≤ (G.card:ℝ)
  have ht : ((B true).card:ℝ) ≤ S.card/8 := h.bad true
  have hf : ((B false).card:ℝ) ≤ S.card/8 := h.bad false
  linarith [h.clean hh,h.mass]

theorem density_pos (T) : 0 < density T := exp_pos _
theorem Trial.some (h : Trial s W H J T S) (hh : 0 < H) :
    ∃ x ∈ S, Good s W H x := by
  have h' := (density_pos T).trans_le (h.good hh)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp h')
  exact ⟨x,mem_filter.mp hx⟩
end
end LargeBases
