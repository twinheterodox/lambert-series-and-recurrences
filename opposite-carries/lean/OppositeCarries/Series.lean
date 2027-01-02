module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

abbrev Row := ℕ → ℕ

/- Weighted adaptation of the series argument in Patterns.Witness by
   twinheterodox, derived from C. M. Hong, 26 December 2026, Lean
   certificate, https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
def F (f : ℕ → ℕ) (n : ℕ) := ∑ d ∈ n.divisors, f d
def value (f : ℕ → ℕ) (b : ℕ) : ℝ := ∑' d : ℕ, (f d:ℝ) / ((b:ℝ)^d-1)
def term (f : ℕ → ℕ) (b m d : ℕ) : ℝ :=
  (f d:ℝ) * (b:ℝ)^(m%d) / ((b:ℝ)^d-1)
def tail (f : ℕ → ℕ) (b m : ℕ) : ℝ := ∑' d, term f b m d

variable {f : ℕ → ℕ} {b M : ℕ}

theorem initial : tail f b 0 = value f b := by simp [tail,term,value]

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

def entry (f : ℕ → ℕ) (b d n : ℕ) : ℝ :=
  if d ∈ n.divisors then (f d:ℝ) * (1/(b:ℝ))^n else 0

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

/- The series expansion and tail estimates of LargeBases.Series and
   LargeBases.Tails, with no rationality or support conditions.
   Derived from Patterns.Witness (C. M. Hong, 26 December 2026,
   https://doi.org/10.5281/zenodo.25645461, CC BY 4.0). -/
structure Bound (f : ℕ → ℕ) (b M : ℕ) : Prop where
  base : 2 ≤ b
  bound : ∀ d, f d ≤ M

variable (h : Bound f b M)
include h
theorem Bound.step (m : ℕ) : (b:ℝ) * tail f b m - tail f b (m+1) = F f (m+1) := by
  unfold tail
  rw [← tsum_mul_left, ← ((term_sum h.base h.bound m).mul_left _).tsum_sub
    (term_sum h.base h.bound (m+1))]
  simp_rw [term_step h.base]
  rw [tsum_eq_sum (s:=(m+1).divisors) (fun d hd => ite_eq_right hd)]
  simp only [F,Nat.cast_sum]
  exact sum_congr rfl fun d hd => ite_eq_left hd

theorem Bound.lambert_series : HasSum (fun n => (F f n:ℝ) * (1/(b:ℝ))^n) (value f b) := by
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

theorem Bound.tail_series (m : ℕ) :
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

end
end OppositeCarries
