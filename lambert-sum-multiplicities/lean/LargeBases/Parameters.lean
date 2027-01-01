module

public import LargeBases.Comparison

@[expose] public section
namespace LargeBases
open E257 Real Finset Filter
noncomputable section
open scoped Classical
variable {f : ℕ → ℕ} {b M J n L U k D B V a₀ r : ℕ}

theorem ratio_mul (hb : 2 ≤ b) : (b:ℝ)*ratio b ≤ 4/3 := by
  have h : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ratio,mul_div_cancel₀ _ h.ne']
  exact exp_quarter

theorem err_scaled (hb : 2 ≤ b) (hm : M ≤ b) (B k : ℕ) :
    err b (expense B M) (2*k) * (b:ℝ)^k ≤
      4*B*budget*(4/3)*((8:ℝ)/9)^k := by
  have h := ratio_nn b
  have hp := budget_pos
  have h1 : (M:ℝ)*ratio b ≤ 4/3 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) h).trans (ratio_mul hb)
  have h2 : ratio b ^ 2 * (b:ℝ) ≤ 8/9 := by
    rw [show ratio b ^ 2 * (b:ℝ) = (b*ratio b)*ratio b by ring]
    exact (mul_le_mul (ratio_mul hb) (ratio_le hb) h (by norm_num)).trans_eq (by norm_num)
  rw [show err b (expense B M) (2*k) * (b:ℝ)^k =
      4*B*budget*(M*ratio b)*(ratio b^2*b)^k by
    rw [err,expense,pow_succ,pow_mul,mul_pow]
    ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
    (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)

theorem choose_depth (B D : ℕ) : ∃ k : ℕ, 0 < k ∧ ∀ b M : ℕ, 2 ≤ b → M ≤ b →
    ∀ r L U : ℕ, (b:ℝ)^r ≤ 2*L → (U:ℝ) ≤ D*(b:ℝ)^r*b →
    RoomFor b M B (r+k) (2*k) L U := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (8:ℝ)/9) (by norm_num)
  have ht' := (ht.comp (tendsto_add_atTop_nat 1)).const_mul (4*B*budget*(4/3))
  rw [mul_zero] at ht'
  obtain ⟨m,he,hd⟩ := ((ht'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
      (eventually_ge_atTop (4*(D:ℝ))))).exists
  let k := m+1
  refine ⟨k,by unfold k; omega,?_⟩
  intro b M hb hm r L U hl hu
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (1:ℝ) ≤ b := by linarith
  have hk : 1 ≤ (b:ℝ)^k := one_le_pow₀ hb'
  have hbk := (err_scaled hb hm B k).trans_lt he
  have hd' : 4*(D:ℝ) ≤ (b:ℝ)^m := hd.trans (pow_le_pow_left₀ (by norm_num) h2 m)
  have hU : 4*(U:ℝ) ≤ (b:ℝ)^(r+k) := by
    rw [pow_add,show k = m+1 from rfl,pow_succ]
    calc
      _ ≤ 4*(D*(b:ℝ)^r*b) := by linarith
      _ = (b:ℝ)^r*(4*D*b) := by ring
      _ ≤ _ := by gcongr
  have herr : err b (expense B M) (2*k) * (b:ℝ)^(r+k) < (b:ℝ)^r/4 := by
    have hr := mul_lt_mul_of_pos_right hbk (by positivity : 0 < (b:ℝ)^r)
    rw [pow_add]
    linarith
  have hp : 0 < (b:ℝ)^(r+k) := by positivity
  have hh : (b:ℝ)^r ≤ (b:ℝ)^(r+k) := pow_le_pow_right₀ hb' (by omega)
  constructor
  · rw [lt_div_iff₀ hp]
    linarith
  · rw [← lt_sub_iff_add_lt,div_lt_iff₀ hp]
    linarith

theorem Data.bigChange (h : Data f b M) (hl : Least f a₀) (R : ℕ) :
    ∃ r L U : ℕ, (b:ℝ)^r ≤ 2*L ∧ (U:ℝ) ≤ (↑(2^(R+1):ℕ):ℝ)*(b:ℝ)^r*b ∧
      Change f a₀ R L U := by
  obtain ⟨V,hv,hc⟩ := hl.first h.bound R (2*(M*2^R)) (by omega)
  refine ⟨Nat.log b V,_,_,?_,?_,hc⟩
  · have hi := Nat.pow_log_le_self b (by omega : V ≠ 0)
    exact_mod_cast (show b^(Nat.log b V) ≤ 2*(V-M*2^R) by omega)
  · have hu := (Nat.lt_pow_succ_log_self h.base V).le
    rw [pow_succ] at hu
    rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left (2^(R+1)) hu

theorem boundedChange : ∃ B D : ℕ, 1 ≤ B ∧ ∀ (f : ℕ → ℕ) (b M a₀ : ℕ), Data f b M →
    M ≤ b → Least f a₀ → ∃ a, a₀ ≤ a ∧ a ≤ B*a₀ ∧ Change f a (count 1) 1 (D*M) := by
  obtain ⟨k,hk,hk'⟩ := choose_depth 1 (2^(count 1+1))
  let n := 2*k
  have hn : 1 ≤ n := by unfold n; omega
  have he : 1 ≤ scale n := by exact_mod_cast (scale_low n).2
  refine ⟨scale n,cap (scale n) (count 1) (count n),he,?_⟩
  intro f b M a₀ h hm hl
  obtain ⟨r,L,U,hL,hU,hc⟩ := h.bigChange hl (count 1)
  have hr := hk' b M h.base hm r L U hL hU
  have hc' := h.compare (H:=r+k+n) hl le_rfl (by rw [one_mul]) le_rfl hc
    (by omega) (by omega) (by unfold n; omega) hr
  refine hl.bounded h.bound ?_ (hc'.2.2.occurs hn)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)

theorem room_one (hb : 2 ≤ b) (hM : 1 ≤ M)
    (hl : 4*(B:ℝ)*budget*(4/3)^2*M < b) (hu : 2*D*M < b) :
    RoomFor b M B 1 1 1 (D*M) := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hq := ratio_nn b
  have := budget_pos
  have he : err b (expense B M) 1 * (b:ℝ)^2 < b := by
    rw [show err b (expense B M) 1 * (b:ℝ)^2 =
        4*B*budget*((b:ℝ)*ratio b)^2*M by unfold err expense; ring]
    exact lt_of_le_of_lt (by gcongr; exact ratio_mul hb) hl
  have he' : err b (expense B M) 1 * (b:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  have hu' : 2*(↑(D*M:ℕ):ℝ) < b := by exact_mod_cast (by rw [← mul_assoc]; exact hu : 2*(D*M) < b)
  unfold RoomFor
  rw [pow_one,lt_div_iff₀ hp,← lt_sub_iff_add_lt,div_lt_iff₀ hp,Nat.cast_one]
  exact ⟨he',by linarith⟩

theorem uniform : ∃ K : ℕ, 1 ≤ K ∧ ∀ (f : ℕ → ℕ) (b M : ℕ), Data f b M → b ≤ K*M := by
  obtain ⟨B,D,hB,hc⟩ := boundedChange
  obtain ⟨A,hA⟩ := exists_nat_gt (4*(B:ℝ)*budget*(4/3)^2)
  let K := A+2*D+1
  have hK : 1 ≤ K := by unfold K; omega
  refine ⟨K,hK,?_⟩
  intro f b M h
  by_contra! hb
  have hm := (Nat.le_mul_of_pos_left M hK).trans hb.le
  obtain ⟨a₀,hl⟩ := h.start
  obtain ⟨a,ha,ha',hc'⟩ := hc f b M a₀ h hm hl
  have h1 : A*M < b := lt_of_le_of_lt (Nat.mul_le_mul_right M (by unfold K; omega)) hb
  have h2 : 2*D*M < b := lt_of_le_of_lt (Nat.mul_le_mul_right M (by unfold K; omega)) hb
  have hr := room_one (B:=B) h.base h.mpos ((mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg _)).trans_lt
    (by exact_mod_cast h1 : (A:ℝ)*M < b)) h2
  obtain ⟨j,hj,hj',hne⟩ :=
    (h.compare hl ha ha' hB hc' (by decide) le_rfl le_rfl hr).1
  omega

theorem necessary : ∃ A n : ℕ, 0 < A ∧ 0 < n ∧
    ∀ (f : ℕ → ℕ) (b : ℕ), Data f b b → Rich f A n := by
  obtain ⟨B,D,hB,hc⟩ := boundedChange
  obtain ⟨k,hk,hk'⟩ := choose_depth B D
  let n := 2*k
  have hn : 0 < n := by unfold n; omega
  have hs : 0 < scale n := by exact_mod_cast (scale_low n).2
  refine ⟨scale n * (B * (n * scale n)),n,by positivity,hn,?_⟩
  intro f b h
  obtain ⟨a₀,hl⟩ := h.start
  obtain ⟨a,ha,ha',hc'⟩ := hc f b b a₀ h le_rfl hl
  have hr := hk' b b h.base le_rfl 0 1 (D*b) (by norm_num) (by simp)
  obtain ⟨_,h0,hd⟩ := h.compare (H:=n) hl ha ha' hB hc' (by omega)
    (by unfold n; omega) le_rfl hr
  exact hd.increase (Nat.mul_le_mul_left _ (ha'.trans (Nat.mul_le_mul_left B h0)))
end
end LargeBases
