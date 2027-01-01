module

public import LargeBases.Mean
public import LargeBases.CRT
public import LargeBases.Peaks

@[expose] public section
namespace LargeBases
open E257 E257.Sieve Real Finset Filter
noncomputable section
open scoped Classical
variable {f : ℕ → ℕ} {b M y y' J n : ℕ} {C : ℝ}

def diff (f : ℕ → ℕ) (y y' j : ℕ) : ℝ := (F f (y+j):ℝ) - F f (y'+j)
def ratio (b : ℕ) : ℝ := exp (1/4)/(b:ℝ)
def err (b : ℕ) (C : ℝ) (n : ℕ) : ℝ := 4*C*ratio b^(n+1)
theorem ratio_nn (b : ℕ) : 0 ≤ ratio b := by unfold ratio; positivity

theorem exp_quarter : exp (1/4) ≤ 4/3 := by
  have h := Real.add_one_le_exp (-(1/4))
  rw [exp_neg] at h
  have h' : (3:ℝ)/4 ≤ (exp (1/4))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (exp_pos _)] at h'
  norm_num at h'
  exact h'

theorem ratio_le (hb : 2 ≤ b) : ratio b ≤ 2/3 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  apply (div_le_iff₀ (by linarith : (0:ℝ) < b)).2
  linarith [exp_quarter]

theorem remainder (hb : 2 ≤ b) (hc : 0 ≤ C) (n : ℕ) :
    ∃ E ≤ err b C n, HasSum (fun i : ℕ => if n ≤ i then C*ratio b^(i+1) else 0) E := by
  have hq := ratio_le hb
  have hn := ratio_nn b
  refine ⟨C*ratio b^(n+1)*(1-ratio b)⁻¹,?_,?_⟩
  · have h : (1-ratio b)⁻¹ ≤ 4 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*ratio b^(n+1))).trans
      (by unfold err; exact le_of_eq (by ring))
  · apply (hasSum_nat_add_iff' n).mp
    rw [sum_eq_zero (fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))),sub_zero]
    refine ((hasSum_geometric_of_lt_one hn (by linarith)).mul_left (C*ratio b^(n+1))).congr_fun ?_
    intro i
    rw [ite_eq_left (Nat.le_add_left _ _),show i+n+1 = n+1+i by omega,pow_add,mul_assoc]

theorem Data.estimate (h : Data f b M) (hj : 0 < J) (hc : 0 ≤ C)
    (hs : ∀ j, 0 < j → j ≤ n → j ≠ J → diff f y y' j ≤ 0)
    (hl : ∀ j, n < j → j ≠ J → diff f y y' j ≤ C*exp ((j:ℝ)/4)) :
    tail f b y - tail f b y' - diff f y y' J / (b:ℝ)^J ≤ err b C n := by
  obtain ⟨E,he,hE⟩ := remainder h.base hc n
  have hsum := ((h.tail_series y).sub (h.tail_series y')).sub
    (hasSum_ite_eq (J-1) (diff f y y' J / (b:ℝ)^J))
  refine (hasSum_le ?_ hsum hE).trans he
  intro i
  rw [← sub_mul]
  change diff f y y' (i+1) * _ - _ ≤ _
  by_cases h1 : i+1 = J
  · rw [ite_eq_left (show i = J-1 by omega),h1,one_div,inv_pow,← div_eq_mul_inv,sub_self]
    have hn := ratio_nn b
    split <;> positivity
  rw [ite_eq_right (show i ≠ J-1 by omega),sub_zero]
  split
  next hi =>
    refine (mul_le_mul_of_nonneg_right (hl (i+1) (by omega) h1)
      (by positivity : 0 ≤ (1/(b:ℝ))^(i+1))).trans_eq ?_
    rw [show ((↑(i+1:ℕ):ℝ)/4) = (↑(i+1:ℕ):ℝ)*(1/4) by ring,
      exp_nat_mul,ratio,div_pow,div_pow,one_pow]
    ring
  next hi => exact mul_nonpos_of_nonpos_of_nonneg (hs (i+1) (by omega) (by omega) h1) (by positivity)

variable {s : Bool → ℕ} {W H j x B : ℕ}

theorem Data.late (h : Data f b M) (hg : Good s W H x) (he : H < j) (i : Bool)
    (z : ℕ) : diff f (cutAt s W x i) z j ≤ budget * M * exp ((j:ℝ)/4) := by
  have ht := hg.2 i j (by omega)
  rw [cost,ite_eq_right (not_le.mpr he)] at ht
  unfold diff
  refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
  refine (Nat.cast_le.mpr (F_le h.bound _)).trans ?_
  rw [Nat.cast_mul,mul_right_comm budget]
  exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)

theorem Data.window (h : Data f b M) (hδ : ∀ m, 0 < m → C ≤ tail f b m - tail f b 0)
    (he : err b (budget*M) H < C) (hh : 0 < H) (hg : Good s W H x)
    (hy : 0 < cutAt s W x true) : ∃ j, 0 < j ∧ j ≤ H ∧ F f j < F f (cutAt s W x true+j) := by
  by_contra! hn
  have hs (j) (hj : 0 < j) (hj' : j ≤ H) : diff f (cutAt s W x true) 0 j ≤ 0 := by
    rw [diff,zero_add,sub_nonpos]
    exact_mod_cast hn j hj hj'
  have := budget_pos
  have hi := h.estimate (by decide : 0 < 1) (by positivity : 0 ≤ budget*M)
    (fun j hj hj' _ => hs j hj hj') (fun _ hj _ => h.late hg hj true 0)
  have hx := div_nonpos_of_nonpos_of_nonneg (hs 1 (by decide) hh)
    (by positivity : 0 ≤ (b:ℝ)^1)
  have hd := hδ _ hy
  linarith

namespace Initial
variable {R a : ℕ}
def modulus (R : ℕ) := (Nat.factorial (8*R+2))^2
theorem mod_pos (R : ℕ) : 0 < modulus R := pow_pos (Nat.factorial_pos _) _

theorem mod_small (p : ℕ) (hp : p.Prime) (h : p ≤ 8*R) : p ∣ modulus R :=
  (Nat.dvd_factorial hp.pos (by omega : p ≤ 8*R+2)).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))

theorem exact_factors (ha : modulus R ∣ a) (hj : 0 < j) (hj' : j ≤ R) (x : ℕ) :
    Nat.gcd (a+j) (modulus R) = j ∧
    Nat.Coprime (quotient (a+j) (modulus R) x) (modulus R) := by
  let F := Nat.factorial (8*R+2)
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

theorem grid (R) : Grid (fun _ => modulus R) (modulus R) R := by
  refine ⟨mod_pos R,mod_small,fun _ _ hj hj' x => (exact_factors (dvd_refl _) hj hj' x).2,?_⟩
  intro _ j hj
  rw [add_comm, Nat.gcd_add_self_left]
  exact (Nat.le_of_dvd (by omega : 0 < j) (Nat.gcd_dvd_left j _)).trans
    (Nat.cast_le (α:=ℝ) |>.mp (by linarith [(scale_low j).1]))

end Initial

open Initial in
theorem Data.start (h : Data f b M) : ∃ a₀, Least f a₀ := by
  obtain ⟨δ,hδ,hd⟩ := h.gap
  have hl : Tendsto (fun H : ℕ => err b (budget*M) H) atTop (nhds 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nn b)
      ((ratio_le h.base).trans_lt (by norm_num : (2:ℝ)/3 < 1))
    simpa only [mul_zero,err,Function.comp_apply] using (he.comp (tendsto_add_atTop_nat 1)).const_mul (4*(budget*M))
  obtain ⟨H,hh,he⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.eventually (gt_mem_nhds hδ))).exists
  apply choose_least
  suffices ∃ c ∈ Icc 1 H, Occurs f c (count H) 1 by
    obtain ⟨c,hc,hc'⟩ := this
    exact ⟨c,(mem_Icc.mp hc).1,_,hc'⟩
  apply occurrence
  intro z
  obtain ⟨T,⟨S,ht⟩,hz⟩ := (((grid H).trial hh 1).and
    ((rises hh).eventually (eventually_ge_atTop z))).exists
  obtain ⟨x,hx,hg⟩ := ht.some hh
  obtain ⟨j,hj,hj',hF⟩ := h.window hd he hh hg (Nat.add_pos_left (mod_pos H) _)
  have hu := (ht.cof hx true hj hj' le_rfl).weaken hz le_rfl
  have hp : part (fun _ => modulus H) (modulus H) j true = j :=
    (exact_factors (dvd_refl _) hj hj' x).1
  rw [split_at,hp,← deposit hj hu.pos] at hF
  obtain ⟨c,hc,w,hw,h1,hf⟩ := fresh_pos hj hu.pos ((lt_add_iff_pos_left _).mp hF)
  exact ⟨c,mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hc,(Nat.le_of_dvd hj (Nat.mem_divisors.mp hc).1).trans hj'⟩,
    w,hu.of_dvd (Nat.mem_divisors.mp hw).1,h1,hf⟩

variable {a a₀ N D v : ℕ} {S : Finset ℕ} {T z : ℝ}

theorem part_pos (s : Bool → ℕ) (W : ℕ) (i : Bool) (hj : 0 < j) :
    0 < part s W j i := Nat.gcd_pos_of_pos_left _ (by omega)

theorem Match.off (m : Match s W H J N D a v) (hj : 0 < j) (hh : j ≤ H)
    (hne : j ≠ J) (i : Bool) : part s W j i = part s W j false := by
  cases i
  · rfl
  · exact m.same j hj hh hne

def extra (f : ℕ → ℕ) (s : Bool → ℕ) (W j x : ℕ) (i : Bool) :=
  fresh f (part s W j false) (rest s W j x i)

theorem Match.delta (m : Match s W H J N D a v) (ht : Trial s W H J T S)
    (hx : x ∈ S) (hj : 0 < j) (hh : j ≤ H) (hne : j ≠ J) (i i' : Bool) :
    diff f (cutAt s W x i) (cutAt s W x i') j =
      (extra f s W j x i:ℝ) - extra f s W j x i' := by
  rw [diff,split_at,split_at s W j x i',m.off hj hh hne i,m.off hj hh hne i',
    ← deposit (part_pos s W false hj) (ht.cof hx i hj hh le_rfl).pos,
    ← deposit (part_pos s W false hj) (ht.cof hx i' hj hh le_rfl).pos]
  simp only [extra,Nat.cast_add,add_sub_add_right_eq_sub]

def expense (B M : ℕ) := (B:ℝ) * (budget*M)

theorem expense_nn (B M : ℕ) : 0 ≤ expense B M := by
  have := budget_pos
  unfold expense
  positivity

theorem Match.outside (m : Match s W H J N D a v) (ht : Trial s W H J T S)
    (hx : x ∈ S) (hg : Good s W H x) (h : Data f b M)
    (ha : 0 < a₀) (hab : a ≤ B*a₀) (hb : 1 ≤ B)
    (he : Exclude f a₀ (count H) z) (hz : z ≤ exp (rate H*T))
    (i i' : Bool) (hj : 0 < j) (hne : j ≠ J) :
    diff f (cutAt s W x i) (cutAt s W x i') j ≤ expense B M * exp ((j:ℝ)/4) := by
  have := budget_pos
  by_cases hh : j ≤ H
  · rw [m.delta ht hx hj hh hne i i']
    have hu := (ht.cof hx i hj hh le_rfl).weaken hz le_rfl
    have hq : (part s W j false:ℝ) / a₀ ≤ B*(scale j:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < (a₀:ℝ))).2
      rw [mul_right_comm]
      exact_mod_cast (m.small _ hj hh hne).1.trans (Nat.mul_le_mul_right _ hab)
    have hc := hg.2 i j hj
    rw [cost,ite_eq_left hh] at hc
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans
      ((fresh_cost (part_pos s W false hj) ha he hu h.bound).trans ?_)
    have hτ : 0 ≤ tau (rest s W j x i) := by unfold tau; positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hτ)
      (Nat.cast_nonneg M)).trans ?_
    rw [mul_assoc (B:ℝ) (scale j:ℝ)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg B))
      (Nat.cast_nonneg M)).trans_eq (by unfold expense; ring)
  · refine (h.late hg (lt_of_not_ge hh) i _).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hb : 1 ≤ (B:ℝ))

end
end LargeBases
