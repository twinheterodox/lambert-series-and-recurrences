module
public import Multiplicity.Divisor

@[expose] public section
namespace Multiplicity
open Finset LargeBases E257.Sieve Filter
noncomputable section

variable {b m d n N : ℕ} {f : ℕ → ℕ} {A : ℝ}

def Control (N : ℕ) (A : ℝ) : Prop :=
  ∀ d ≤ 4*N+2, ∀ j : ℕ, tau (d+j+1) ≤ A*((j:ℝ)+1)

theorem weighted (A : ℝ) : HasSum (fun j : ℕ => A*((j:ℝ)+1)*(1/2:ℝ)^j) (4*A) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/2:ℝ)) (by norm_num)
  have h' := hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  convert (h.add h').mul_left A using 1
  · ext j
    ring
  · ring

theorem tail_small (hb : 2 ≤ b) (hf : ∀ i, f i < b) (ha : 0 < A)
    (hc : Control N A) (hd : d ≤ 4*N+2) : tail f b d ≤ 4*A := by
  have h := tail_series hb (fun i => (hf i).le) d
  rw [← h.tsum_eq,← (weighted A).tsum_eq]
  apply Summable.tsum_le_tsum _ h.summable (weighted A).summable
  intro j
  have he : (F f (d+j+1):ℝ) ≤ A*((j:ℝ)+1)*b := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc d hd j) (Nat.cast_nonneg b))
    unfold tau
    exact_mod_cast F_le (fun i => (hf i).le) _
  have hi : 1/(b:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
  calc
    _ ≤ A*((j:ℝ)+1)*b*(1/(b:ℝ))^(j+1) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = A*((j:ℝ)+1)*(1/(b:ℝ))^j := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi j) (by positivity)

theorem window (h : Endpoint b m f) (ha : 0 < A) (hb : 4*A^2 < b) (hc : Control N A) :
    Segment m (4*N+2) (bits b m f) := by
  apply h.segment
  intro n hn hn'
  have ht : tau n ≤ A := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hc (n-1) (by omega) 0
  suffices ((|V m (bits b m f) n|:ℤ):ℝ) < b by exact_mod_cast this
  have hterm (d : ℕ) (hd : d ∈ n.divisors) :
      ((|ArithmeticFunction.moebius (n/d) *
        (if m < d then Z (bits b m f) (d+1) else 0)|:ℤ):ℝ) ≤ 4*A := by
    split
    next hmd =>
      have hp := h.positive (show m < d+1 by omega)
      have hv := (mul_le_mul_of_nonneg_right (ArithmeticFunction.abs_moebius_le_one (n:=n/d)) hp.le)
      rw [one_mul] at hv
      rw [abs_mul,abs_of_pos hp]
      apply (Int.cast_le.mpr hv).trans
      rw [bits,Z_inv (by omega),h.integralH hmd.le]
      exact tail_small h.base h.rep.2.1 ha hc ((Nat.le_of_dvd (by omega : 0 < n)
        (Nat.mem_divisors.mp hd).1).trans hn')
    next => simp; positivity
  unfold V inverse
  apply lt_of_le_of_lt (Int.cast_le.mpr (Finset.abs_sum_le_sum_abs _ _))
  rw [Int.cast_sum]
  apply lt_of_le_of_lt (sum_le_sum hterm)
  rw [sum_const,nsmul_eq_mul]
  unfold tau at ht
  nlinarith

theorem Segment.compare (h : Segment m (4*N+2) (bits b m f)) (h' : Endpoint b m f)
    (hm : m ≤ N) {u : ℕ → ℤ} (hu : Rule m u) (hn : m < n) (hn' : n ≤ m+N) :
    (f n:ℤ) = b * u n - V m u n := by
  have he (i : ℕ) (hi : i ≤ n+1) : bits b m f i = u i :=
    agree h'.pos h (hu.seg _) (by omega)
  rw [h'.affine hn,V_eq he,he n (by omega)]

theorem short (h : Endpoint b m f) (hn : m < n) (hn' : n ≤ 2*m) : f n + 1 = b := by
  have hb := h.base
  have hp : pref b f m = 0 := by
    exact sum_eq_zero fun i hi => by rw [h.zero (Nat.le_of_lt_succ (mem_range.mp hi))]; simp
  have ha : ∀ j ≥ m, pref b f j + (b:ℝ) * w b (j+1) ≤ (b:ℝ)*w b (m+1) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [hp]
    | succ j hj ih =>
      rw [pref_step]
      have hr := reserve_step hb (h.rep.2.1 (j+1)) j
      unfold reserve at hr
      have hc : (f (j+1):ℝ)+1 ≤ b := by exact_mod_cast h.rep.2.1 _
      have hw := w_lt hb (Nat.succ_pos j) (Nat.succ_pos 0)
      rw [pow_one,mul_one_div,lt_div_iff₀ (by positivity)] at hw
      linarith [mul_le_mul_of_nonneg_right hc (w_pos hb (Nat.succ_pos j)).le]
  have hl : reserve b m < 1/(b:ℝ)^(2*m) := by
    have hm := h.pos
    have bp := one_lt hb
    have hs := denom hb (Nat.succ_ne_zero m)
    have h₁ : (b:ℝ)^m < (b:ℝ)^m * b - 1 := by
      have hm' := one_lt_pow₀ bp (by omega : m ≠ 0)
      have hbb : (2:ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    rw [reserve,w,pow_succ,two_mul,pow_add]
    rw [pow_succ,mul_comm] at hs
    field_simp
    nlinarith
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have ht := (gap hb h.rep.2.1 (Nat.succ_pos j)).2
  rw [pref_step,h.rep.2.2.2] at ht
  have hw := (one_div_le_one_div_of_le (by positivity : 0 < (b:ℝ)^(j+1))
    (pow_le_pow_right₀ (one_lt hb).le hn')).trans_lt (w_gt hb (Nat.succ_pos j))
  have hf := h.rep.2.1 (j+1)
  by_contra hne
  change f (j+1)+1 ≠ b at hne
  have he : (f (j+1):ℝ)+2 ≤ b := by exact_mod_cast (show f (j+1)+2 ≤ b by omega)
  unfold reserve at hl
  linarith [mul_le_mul_of_nonneg_right he (w_pos hb (Nat.succ_pos j)).le,ha j (by omega)]

theorem above {u : ℕ → ℤ} (hu : Rule m u) (hn : m < n) (hn' : n ≤ 2*m) :
    u n = 1 ∧ V m u n = 1 := by
  have hsub (j : ℕ) (hj : m < j) (hj' : j ≤ 2*m+1) : Z u j = u j ∧ u j = 1 := by
    have he : Z u j = u j := by
      unfold Z
      rw [← Nat.insert_self_properDivisors (by omega : j ≠ 0),sum_insert Nat.self_notMem_properDivisors]
      exact add_eq_left.mpr (sum_eq_zero fun d hd => hu.1 d (by have := low hd; omega))
    obtain ⟨hpos,hbit⟩ := hu.2.2 j hj
    rw [he] at hpos
    exact ⟨he,by split at hbit <;> omega⟩
  refine ⟨(hsub _ hn (by omega)).2,?_⟩
  simp only [V,inverse]
  rw [← Nat.insert_self_properDivisors (by omega : n ≠ 0),sum_insert Nat.self_notMem_properDivisors,
    ite_eq_left hn,Nat.div_self (by omega),ArithmeticFunction.moebius_apply_one,one_mul,
    (hsub (n+1) (by omega) (by omega)).1,(hsub (n+1) (by omega) (by omega)).2]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro d hd
  rw [ite_eq_right (by have := low hd; omega : ¬ m < d),mul_zero]

end
end Multiplicity
