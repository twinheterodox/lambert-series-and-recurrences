module

public import LargeBases.Tools
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/- Weighted adaptation of the series argument in Patterns.Witness by
   twinheterodox, derived from C. M. Hong, 26 December 2026, Lean
   certificate, https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
namespace LargeBases
open Finset
noncomputable section

def F (f : ℕ → ℕ) (n : ℕ) := ∑ d ∈ n.divisors, f d
def value (f : ℕ → ℕ) (b : ℕ) : ℝ := ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d-1)
def term (f : ℕ → ℕ) (b m d : ℕ) : ℝ :=
  (f d:ℝ) * (b:ℝ)^(m%d) / ((b:ℝ)^d-1)
def tail (f : ℕ → ℕ) (b m : ℕ) : ℝ := ∑' d, term f b m d

variable {f : ℕ → ℕ} {b M : ℕ}

theorem initial : tail f b 0 = value f b := by simp [tail,term,value]

structure Data (f : ℕ → ℕ) (b M : ℕ) : Prop where
  base : 2 ≤ b
  bound : ∀ d, f d ≤ M
  inf : (Function.support f).Infinite
  rat : ¬ Irrational (value f b)

theorem denom (hb : 2 ≤ b) {d : ℕ} (hd : d ≠ 0) : 0 < (b:ℝ)^d - 1 := by
  have h : 1 < (b:ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact sub_pos.mpr (one_lt_pow₀ h hd)

theorem term_sum (hb : 2 ≤ b) (hf : ∀ d, f d ≤ M) (m : ℕ) :
    Summable (term f b m) := by
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : (1:ℝ) < b := by linarith
  have hp : 0 < (b:ℝ) := by linarith
  have hg := (summable_geometric_of_lt_one (r := 1/(b:ℝ)) (by positivity)
    ((div_lt_one hp).mpr h)).mul_left (2*(M:ℝ)*(b:ℝ)^m)
  apply Summable.of_nonneg_of_le _ _ hg
  · intro d
    by_cases hd : d = 0
    · simp [term,hd]
    exact div_nonneg (by positivity) (denom hb hd).le
  · intro d
    by_cases hd : d = 0
    · simp [term,hd]; positivity
    have hi : (2:ℝ) ≤ (b:ℝ)^d :=
      hb2.trans (by simpa using pow_le_pow_right₀ h.le (Nat.pos_of_ne_zero hd))
    have he := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr (hf d))
      (pow_le_pow_right₀ h.le (Nat.mod_le m d)) (by positivity) (by positivity)
    have hr := denom hb hd
    unfold term
    rw [div_pow,one_pow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (b:ℝ)^d by positivity),
      mul_nonneg (show 0 ≤ (M:ℝ)*b^m by positivity) (sub_nonneg.mpr hi)]

theorem converges (hb : 2 ≤ b) (hf : ∀ d, f d ≤ M) :
    Summable (fun d : ℕ => (f d:ℝ) / ((b:ℝ)^d-1)) := by
  simpa [show term f b 0 = fun d => (f d:ℝ) / ((b:ℝ)^d-1) by funext d; simp [term]] using term_sum hb hf 0

variable (h : Data f b M)
include h

theorem Data.strict {m : ℕ} (hm : 0 < m) : tail f b 0 < tail f b m := by
  obtain ⟨d,hd,hdm⟩ := h.inf.exists_gt m
  have hh : 1 < (b:ℝ) := by exact_mod_cast h.base
  apply Summable.tsum_lt_tsum (i:=d) _ _ (term_sum h.base h.bound 0) (term_sum h.base h.bound m)
  · intro t
    by_cases ht : t = 0
    · simp [term,ht]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh.le (by simp : 0%t ≤ m%t)) (by positivity))
      (denom h.base ht).le
  · have hd0 : d ≠ 0 := by omega
    have hf : 0 < f d := Nat.pos_of_ne_zero hd
    simp only [term,Nat.zero_mod,pow_zero,Nat.mod_eq_of_lt hdm]
    exact (div_lt_div_iff_of_pos_right (denom h.base hd0)).mpr
      (mul_lt_mul_of_pos_left (one_lt_pow₀ hh hm.ne') (by positivity))

omit h in
theorem term_step (hb : 2 ≤ b) (m d : ℕ) :
    b * term f b m d - term f b (m+1) d =
    if d ∈ (m+1).divisors then (f d : ℝ) else 0 := by
  by_cases hd0 : d = 0
  · simp [hd0,term,Nat.mem_divisors]
  have hd := Nat.pos_of_ne_zero hd0
  have r := Nat.mod_lt m hd
  have hs := denom hb hd0
  have e : (m+1)%d = (m%d + 1)%d := (Nat.mod_add_mod _ _ _).symm
  simp only [term,Nat.mem_divisors,Nat.dvd_iff_mod_eq_zero,e]
  by_cases h1 : m%d + 1 = d
  · rw [h1,Nat.mod_self,ite_eq_left ⟨rfl,by omega⟩,pow_zero]
    field_simp
    rw [show (b:ℝ)^d = (b:ℝ)^(m%d) * b from
      (congrArg (fun j => (b:ℝ)^j) h1.symm).trans (pow_succ _ _)]
    ring
  · rw [Nat.mod_eq_of_lt (show m%d+1 < d by omega), ite_eq_right (by omega), pow_succ]
    ring

theorem Data.step (m : ℕ) : (b:ℝ) * tail f b m - tail f b (m+1) = F f (m+1) := by
  unfold tail
  rw [← tsum_mul_left, ← ((term_sum h.base h.bound m).mul_left _).tsum_sub
    (term_sum h.base h.bound (m+1))]
  simp_rw [term_step h.base]
  rw [tsum_eq_sum (s:=(m+1).divisors) (fun d hd => ite_eq_right hd)]
  simp only [F,Nat.cast_sum]
  exact sum_congr rfl fun d hd => ite_eq_left hd

theorem Data.integer_tails :
    ∃ D : ℤ, 0 < D ∧ ∃ u : ℕ → ℤ,
      (∀ m, (u m : ℝ) = D * tail f b m) ∧
      ∀ m, u (m+1) = b * u m - D * F f (m+1) := by
  have hr := h.rat
  rw [irrational_iff_ne_rational] at hr
  push Not at hr
  obtain ⟨x,y,hy,he⟩ := hr
  have h0 : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  let D := y*y
  have hi : ∀ m, ∃ z : ℤ, (z:ℝ) = D * tail f b m := by
    intro m
    induction m with
    | zero =>
      refine ⟨x*y, ?_⟩
      rw [initial,he]
      dsimp [D]
      push_cast
      field_simp
    | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨b*z-D*F f (m+1),?_⟩
      push_cast
      rw [hz]
      linear_combination (D:ℝ) * h.step m
  choose u hu using hi
  refine ⟨D,mul_self_pos.mpr hy,u,hu,?_⟩
  intro m
  apply Int.cast_injective (α:=ℝ)
  push_cast
  rw [hu,hu]
  linear_combination -(D:ℝ) * h.step m

theorem Data.gap : ∃ δ : ℝ, 0 < δ ∧ ∀ m, 0 < m → δ ≤ tail f b m - tail f b 0 := by
  obtain ⟨D,hD,u,hu,_⟩ := h.integer_tails
  refine ⟨1 / D, by positivity, fun m hm => ?_⟩
  have ht := mul_lt_mul_of_pos_left (h.strict hm) (show 0 < (D:ℝ) by exact_mod_cast hD)
  rw [← hu,← hu] at ht
  have he : (u 0:ℝ) + 1 ≤ u m := by
    exact_mod_cast Int.add_one_le_of_lt (show u 0 < u m by exact_mod_cast ht)
  rw [hu,hu] at he
  exact (div_le_iff₀ (by positivity : 0 < (D:ℝ))).mpr (by linarith)

omit h in
def entry (f : ℕ → ℕ) (b d n : ℕ) : ℝ :=
  if d ∈ n.divisors then (f d:ℝ) * (1/(b:ℝ))^n else 0

omit h in
theorem row (hb : 2 ≤ b) (d : ℕ) : HasSum (entry f b d) (term f b 0 d) := by
  by_cases hd : d ≠ 0
  · let g : ℕ → ℕ := fun i => d * (i+1)
    have inj : Function.Injective g := fun i j he =>
      Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) he)
    have hz : ∀ x ∉ Set.range g, entry f b d x = 0 := by
      intro x hx
      apply ite_eq_right
      intro he
      obtain ⟨⟨m,rfl⟩,h0⟩ := Nat.mem_divisors.mp he
      cases m with
      | zero => simp at h0
      | succ m => exact hx ⟨m,rfl⟩
    apply (inj.hasSum_iff hz).mp
    have hh : (1:ℝ) < b := by exact_mod_cast hb
    have bp : (0:ℝ) < b := by linarith
    have hr : (1/(b:ℝ))^d < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one bp).mpr hh) hd
    have hs := ((hasSum_geometric_of_lt_one (by positivity) hr).mul_left
      ((1/(b:ℝ))^d)).mul_left (f d:ℝ)
    have eq : term f b 0 d = f d * ((1/(b:ℝ))^d * (1-(1/(b:ℝ))^d)⁻¹) := by
      have := denom hb hd
      simp only [term,Nat.zero_mod,pow_zero,div_pow,one_pow]
      field_simp
    rw [eq]
    refine hs.congr_fun ?_
    intro i
    have hm : d ∈ (g i).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.mul_ne_zero hd (Nat.succ_ne_zero i)⟩
    simp only [Function.comp_apply,entry,ite_eq_left hm,g,pow_mul,pow_succ]
    ring
  · have hz : entry f b d = fun _ => 0 := by
      funext n
      simp [entry,not_ne_iff.mp hd]
    rw [hz]
    simp [term,not_ne_iff.mp hd]

theorem Data.lambert_series : HasSum (fun n => (F f n:ℝ) * (1/(b:ℝ))^n) (value f b) := by
  have hs : Summable (Function.uncurry (entry f b)) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry,entry]; split <;> positivity)).mpr
    refine ⟨fun d => (row h.base d).summable, ?_⟩
    simp only [Function.uncurry,fun d => (row (f:=f) h.base d).tsum_eq]
    exact term_sum h.base h.bound 0
  have col (n : ℕ) : (∑' d, entry f b d n) = (F f n:ℝ) * (1/(b:ℝ))^n := by
    rw [tsum_eq_sum (f:=fun d => entry f b d n) (s:=n.divisors) (fun d hd => ite_eq_right hd)]
    simp only [F,Nat.cast_sum,sum_mul]
    exact sum_congr rfl (fun d hd => ite_eq_left hd)
  have hc := hs.prod_symm.prod.hasSum
  simp only [Function.uncurry, Prod.swap_prod_mk, col] at hc
  convert hc using 1
  rw [← initial]
  unfold tail
  simpa only [fun d => (row (f:=f) h.base d).tsum_eq, col] using hs.tsum_comm.symm

theorem Data.tail_series (m : ℕ) :
    HasSum (fun j : ℕ => (F f (m+j+1):ℝ) * (1/(b:ℝ))^(j+1)) (tail f b m) := by
  have hb := h.base
  induction m with
  | zero =>
    have hs := (hasSum_nat_add_iff' 1).mpr h.lambert_series
    simpa [initial,F] using hs
  | succ m ih =>
    have hs := ((hasSum_nat_add_iff' 1).mpr ih).mul_left (b:ℝ)
    have h0 : (b:ℝ) ≠ 0 := by positivity
    simp only [sum_range_one,add_zero,Nat.zero_add,pow_one] at hs
    have eq : tail f b (m+1) = (b:ℝ) * (tail f b m - (F f (m+1):ℝ)*(1/b)) := by
      rw [mul_sub]
      have t := h.step m
      rw [sub_eq_iff_eq_add.mp t]
      field_simp
      ring
    rw [eq]
    refine hs.congr_fun ?_
    intro j
    rw [show m+1+j = m+(j+1) by omega,pow_succ _ (j+1)]
    field_simp

omit h in
theorem repeats {α : Type*} [Finite α] (u : ℕ → α)
    (hs : ∀ i j, u i = u j → u (i+1) = u (j+1)) :
    ∃ N D : ℕ, 0 < D ∧ ∀ i j, N ≤ i → N ≤ j → i ≡ j [MOD D] → u i = u j := by
  obtain ⟨x,y,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite u
  wlog hxy : x < y generalizing x y
  · exact this y x hne.symm he.symm (by omega)
  let D := y - x
  have step (i) (hi : x ≤ i) : u i = u (i+D) := by
    induction i,hi using Nat.le_induction with
    | base => rwa [show x+D = y by unfold D; omega]
    | succ i _ ih => rw [Nat.succ_add]; exact hs _ _ ih
  have forward (i j : ℕ) (hi : x ≤ i) (hij : i ≤ j) (hc : i ≡ j [MOD D]) :
      u i = u j := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hij).mp hc
    rw [show j = i + D*k by omega]
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.trans (step _ (by omega))
  refine ⟨x,D,by unfold D; omega,fun i j hi hj hc => ?_⟩
  rcases le_total i j with hij|hji
  · exact forward i j hi hij hc
  · exact (forward j i hj hji hc.symm).symm

theorem Data.period :
    ∃ N D : ℕ, 0 < D ∧ ∀ i j, N ≤ i → N ≤ j → i ≡ j [MOD D] →
      ∃ z : ℤ, tail f b i - tail f b j = z := by
  obtain ⟨Q,hQ,u,hu,hs⟩ := h.integer_tails
  let q := Q.toNat
  have hq : (q:ℤ) = Q := Int.toNat_of_nonneg hQ.le
  have : NeZero q := ⟨by omega⟩
  have hz : (Q:ZMod q) = 0 := by rw [← hq,Int.cast_natCast,ZMod.natCast_self]
  obtain ⟨N,D,hD,hd⟩ := repeats (fun i => (u i : ZMod q)) (by
    intro i j hij
    simp only [hs,Int.cast_sub,Int.cast_mul,hz,zero_mul,sub_zero]
    rw [hij])
  refine ⟨N,D,hD,fun i j hi hj hc => ?_⟩
  have eq : ((u i - u j : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub,sub_eq_zero]
    exact hd i j hi hj hc
  have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
  rw [hq] at hdv
  obtain ⟨z,hz'⟩ := hdv
  refine ⟨z, mul_left_cancel₀ (by positivity : (Q:ℝ) ≠ 0) ?_⟩
  rw [mul_sub,← hu,← hu]
  exact_mod_cast hz'
end
end LargeBases
