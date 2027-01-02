module
public import OppositeCarries.Encode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

open Real

def fraction (b : ℕ) : ℝ := ((b:ℝ)-1)^4 / b^6
def delta (b : ℕ) : ℝ := ((b:ℝ)-1)^4 / (90*(b:ℝ)^6*log b)
def rate (b : ℕ) : ℝ := (1-delta b)*log b
def growth (b m : ℕ) : ℝ := (b:ℝ)^((1-delta b)*(m:ℝ))
def marginSlots (b m : ℕ) := (m+6)*b^2
def budget (rev : Bool) (b m r : ℕ) := marginSlots b m * countBound rev b (m+2) r

variable {b m N r : ℕ} {s : ℝ}

lemma fraction_range (hb : 2 ≤ b) : 0 < fraction b ∧ fraction b < 1 := by
  have hp := one_lt hb
  have ht : 0 < (b:ℝ)-1 := by linarith
  unfold fraction
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  exact (pow_lt_pow_left₀ (by linarith : (b:ℝ)-1 < b) ht.le (by decide : 4 ≠ 0)).trans_le
    (pow_le_pow_right₀ hp.le (by decide))

lemma loss_cast (hb : 2 ≤ b) :
    ((b^8-loss b:ℕ):ℝ) = (b:ℝ)^8*(1-fraction b) := by
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  rw [Nat.cast_sub (loss_le hb),loss,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_sub (by nlinarith : b ≤ b^2),Nat.cast_pow,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ b)]
  unfold fraction
  push_cast
  field_simp

lemma rate_eq (hb : 2 ≤ b) : rate b = log b - fraction b/90 := by
  have ht := log_pos (one_lt hb)
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  unfold rate delta fraction
  field_simp

lemma growth_eq (hb : 2 ≤ b) (m : ℕ) : growth b m = exp (rate b*m) := by
  rw [growth,rpow_def_of_pos (by have := one_lt hb; linarith : (0:ℝ) < b),rate]
  congr 1
  ring

lemma count_eq (hb : 2 ≤ b) (rev : Bool) (N r : ℕ) :
    (countBound rev b N r:ℝ) = (capacity b N:ℝ)^(r+15) *
      ((b:ℝ)^(2*stride N r+(N+1))*(1-fraction b)^(blocks N*2)) := by
  unfold countBound
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow,loss_cast hb,mul_pow,← pow_mul,← pow_mul,
    ← mul_assoc ((b:ℝ)^(rest rev N).card),← pow_add,rest_count,← mul_assoc ((b:ℝ)^(2*stride N r)),← pow_add]

lemma budget_exp (hb : 2 ≤ b) (rev : Bool) (m r : ℕ) :
    (budget rev b m r:ℝ) ≤ (marginSlots b m:ℝ)^(r+16) *
      exp ((2*(stride (m+2) r:ℝ)+(m+3))*log b +
        ((blocks (m+2):ℝ)*2)*log (1-fraction b)) := by
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  have hf : 0 < 1-fraction b := sub_pos.mpr (fraction_range hb).2
  have he : (2*(stride (m+2) r:ℝ)+(m+3)) = ((2*stride (m+2) r+(m+2+1):ℕ):ℝ) := by
    push_cast
    ring
  have he' : (blocks (m+2):ℝ)*2 = ((blocks (m+2)*2:ℕ):ℝ) := by push_cast; rfl
  rw [budget,Nat.cast_mul,count_eq hb,exp_add,he,he',exp_nat_mul,exp_nat_mul,exp_log hp,
    exp_log hf,← mul_assoc,pow_succ' _ (r+15)]
  have h : capacity b (m+2) ≤ marginSlots b m := by
    unfold capacity marginSlots
    have : 1 ≤ b^2 := by nlinarith
    nlinarith
  gcongr

lemma rate_slack (hb : 2 ≤ b) :
    ∃ s : ℝ, 0 < s ∧ log (1-fraction b) + fraction b = -(180*s) := by
  obtain ⟨hl,hh⟩ := fraction_range hb
  have h := log_lt_sub_one_of_pos (by linarith : 0 < 1-fraction b) (by linarith)
  exact ⟨-(log (1-fraction b)+fraction b)/180,by linarith,by ring⟩

lemma mesh_size (hs : 0 < s) (hb : 2 ≤ b) :
    ∃ r : ℕ, 0 < r ∧ 2*log b ≤ s*r := by
  have hp := log_pos (one_lt hb)
  obtain ⟨r,hr⟩ := exists_nat_gt (2*log b/s)
  have hr' := (div_lt_iff₀ hs).mp hr
  have hh : (0:ℝ) < r := (by positivity : 0 < 2*log b/s).trans hr
  exact ⟨r,by exact_mod_cast hh,by linarith⟩

lemma linear_budget (hb : 2 ≤ b) (hs : 0 < s)
    (he : log (1-fraction b)+fraction b = -(180*s))
    (_hr : 0 < r) (hr' : 2*log b ≤ s*r) (m : ℕ) :
    (2*(stride (m+2) r:ℝ)+(m+3))*log b + ((blocks (m+2):ℝ)*2)*log (1-fraction b) ≤
      (5*log b+2*s-14*log (1-fraction b)) + (rate b-s)*m := by
  have hd : (((m+2)/r:ℕ):ℝ)*(r:ℝ) ≤ m+2 := by
    exact_mod_cast Nat.div_mul_le_self (m+2) r
  have hw : 2*((stride (m+2) r:ℝ)-1)*log b ≤ s*(m+2) := by
    rw [stride,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    linarith only [mul_le_mul_of_nonneg_left hd hs.le,mul_le_mul_of_nonneg_left hr'
      (Nat.cast_nonneg (α:=ℝ) ((m+2)/r))]
  have hk : (m:ℝ) ≤ 90*((blocks (m+2):ℝ)*2+14) := by
    exact_mod_cast (show m ≤ 90*(blocks (m+2)*2+14) by unfold blocks; omega)
  have hf := (fraction_range hb).1
  have hlog : log (1-fraction b) < 0 := by linarith
  rw [rate_eq hb]
  linarith only [hw,mul_le_mul_of_nonneg_right hk (neg_nonneg.mpr hlog.le),
    congrArg (fun z => z*(m:ℝ)) he]

lemma poly_budget (hs : 0 < s) (hm : 1 ≤ m) (b p : ℕ) :
    (marginSlots b m:ℝ)^p ≤ ((7*(b:ℝ)^2/s)^p * p.factorial) * exp (s*m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h : (marginSlots b m:ℝ) ≤ (7*(b:ℝ)^2/s)*(s*m) := by
    unfold marginSlots
    push_cast
    rw [← mul_assoc,div_mul_cancel₀ _ hs.ne']
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (sq_nonneg (b:ℝ))]
  have hw := (div_le_iff₀ (by positivity : (0:ℝ) < p.factorial)).mp
    (pow_div_factorial_le_exp (s*m) (by positivity) p)
  refine (pow_le_pow_left₀ (by positivity) h p).trans ?_
  rw [mul_pow,mul_assoc,mul_comm (p.factorial:ℝ)]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem budget_bound (hb : 2 ≤ b) :
    ∃ r : ℕ, 0 < r ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≥ 1, ∀ rev,
      (budget rev b m r:ℝ) ≤ C * growth b m := by
  obtain ⟨s,hs,he⟩ := rate_slack hb
  obtain ⟨r,hr,hr'⟩ := mesh_size hs hb
  let A := (7*(b:ℝ)^2/s)^(r+16) * (Nat.factorial (r+16):ℝ)
  let B := 5*log b+2*s-14*log (1-fraction b)
  refine ⟨r,hr,max 1 (A*exp B),le_max_left _ _,?_⟩
  intro m hm rev
  rw [growth_eq hb]
  refine (budget_exp hb rev m r).trans ?_
  refine (mul_le_mul (poly_budget hs hm b (r+16)) (exp_le_exp.mpr
    (linear_budget hb hs he hr hr' m)) (exp_pos _).le (by positivity)).trans ?_
  refine le_trans (b:=A*exp B*exp (rate b*m)) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  change A * exp (s*m) * exp (B + (rate b-s)*m) = _
  rw [mul_assoc A,mul_assoc A,← exp_add,← exp_add]
  congr 2
  ring

end
end OppositeCarries
