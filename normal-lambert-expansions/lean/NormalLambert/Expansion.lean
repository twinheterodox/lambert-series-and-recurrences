module
public import NormalLambert.Bounds
public import NormalLambert.Weight
public import NormalLambert.Words

@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter
open scoped Classical Topology
noncomputable section

variable {a c f g : Row} {n i j k q b m L : ℕ} {x : ℝ}

/-- All contributions except the current digit of the forced row. -/
def coeff (b : ℕ) (a c : Row) (i : ℕ) : ℕ :=
  b*c i + ∑ d ∈ i.properDivisors, joinRow b a c d

def window (b L : ℕ) (a c : Row) (n : ℕ) : ℝ :=
  ∑ j ∈ range L, (coeff b a c (n+j):ℝ) * scale b j

def residual (b : ℕ) (a c : Row) (n : ℕ) : ℝ :=
  tail (joinRow b a c) b n - NormalLambert.remainder b a n

lemma coeff_split (b : ℕ) (a c : Row) (hi : 0 < i) :
    F (joinRow b a c) i = a i + coeff b a c i := by
  rw [F,← Nat.cons_self_properDivisors hi.ne',sum_cons,coeff,← add_assoc]
  rfl

lemma as_bound (hb : 2 ≤ b) (hf : Digits q f) : Bound f b q :=
  ⟨hb,fun i => (hf.2 i).le⟩

lemma residual_step (hb : 2 ≤ b) (ha : Digits b a) (hc : Digits k c) (n : ℕ) :
    b*residual b a c n = coeff b a c (n+1) + residual b a c (n+1) := by
  have ht := (as_bound hb (joined ha hc)).step n
  rw [coeff_split b a c (Nat.succ_pos n),Nat.cast_add] at ht
  unfold residual
  rw [mul_sub,rem_step hb ha]
  linarith

lemma div_bound (hf : Digits q f) (i : ℕ) : F f i ≤ i*q := by
  have h : i.divisors ⊆ Icc 1 i := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1⟩
  exact (sum_le_sum (s:=i.divisors) (fun d _ => (hf.2 d).le)).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_card h))

lemma tail_bound (hb : 2 ≤ b) (hf : Digits q f) (n : ℕ) :
    tail f b n ≤ ((n:ℝ)+2)*q := by
  let u (j : ℕ) := ((n:ℝ)+j+2)*q*scale b j
  have h (j : ℕ) : (F f (n+j+1):ℝ)*(1/(b:ℝ))^(j+1) ≤ u j-u (j+1) := by
    have he := Nat.cast_le (α:=ℝ) |>.mpr (div_bound hf (n+j+1))
    push_cast at he
    rw [div_pow,one_pow,← scale]
    unfold u
    rw [← scale_succ hb j]
    push_cast
    have hp := scale_pos hb (j+1)
    have ht := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ b by exact_mod_cast hb)
      (show 0 ≤ ((n:ℝ)+j+2)*q*scale b (j+1) by positivity)
    linarith [mul_le_mul_of_nonneg_right he hp.le]
  refine le_of_tendsto ((as_bound hb hf).tail_series n).tendsto_sum_nat
    (Eventually.of_forall fun m => (sum_le_sum (s:=range m) (fun j _ => h j)).trans ?_)
  rw [sum_range_sub']
  have hu : 0 ≤ u m := mul_nonneg (by positivity) (scale_pos hb m).le
  refine (sub_le_self _ hu).trans ?_
  simp [u,scale]

lemma residual_bound (hb : 2 ≤ b) (ha : Digits b a) (hc : Digits k c) (n : ℕ) :
    0 ≤ residual b a c n ∧ residual b a c n ≤ ((n:ℝ)+2)*(b*k:ℕ) := by
  have h := rem_bounds hb ha n
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ h.2.1).trans (tail_bound hb (joined ha hc) n)⟩
  apply hasSum_le _ h.1.hasSum ((as_bound hb (joined ha hc)).tail_series n)
  intro j
  rw [div_pow,one_pow,mul_one_div,show n+j+1=n+1+j by omega,coeff_split b a c (by omega)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_add_right _ _

lemma scaled (hb : 2 ≤ b) (hf : Digits q f) (n : ℕ) :
    ∃ z : ℤ, (b:ℝ)^n * value f b = z + tail f b n := by
  induction n with
  | zero => exact ⟨0,by simp [initial]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(b:ℤ)*z + F f (n+1),?_⟩
    rw [pow_succ',mul_assoc,hz]
    push_cast
    linarith [(as_bound hb hf).step n]

lemma scan (hb : 2 ≤ b) (ha : Digits b a) (hc : Digits k c) (n L : ℕ) :
    ∃ z : ℤ, (b:ℝ)^(n+1)*value (joinRow b a c) b - window b (L+1) a c (n+1) =
      ((b:ℝ)*z + a (n+1)) + NormalLambert.remainder b a (n+1) +
        scale b L * residual b a c (n+1+L) := by
  induction L with
  | zero =>
    obtain ⟨z,hz⟩ := scaled hb (joined ha hc) n
    refine ⟨z,?_⟩
    rw [pow_succ',mul_assoc,hz,window,sum_range_one,add_zero,scale,pow_zero,div_one]
    have ht := (as_bound hb (joined ha hc)).step n
    rw [coeff_split b a c (Nat.succ_pos n),Nat.cast_add] at ht
    unfold residual
    linarith
  | succ L ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z,?_⟩
    unfold window at *
    rw [sum_range_succ,← sub_sub,hz,← add_assoc (n+1) L 1,← scale_succ hb L]
    linarith [congrArg (fun y => scale b (L+1) * y) (residual_step hb ha hc (n+1+L))]

end
end NormalLambert
