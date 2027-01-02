module
public import OppositeCarries.Series

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

def w (b n : ℕ) : ℝ := 1 / ((b:ℝ)^n - 1)
def pref (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ range (n+1), (f d:ℝ) * w b d

variable {b q m n : ℕ} {f g : ℕ → ℕ} {x : ℝ}

theorem one_lt (hb : 2 ≤ b) : (1:ℝ) < b := by exact_mod_cast hb

theorem w_pos (hb : 2 ≤ b) (hn : 0 < n) : 0 < w b n :=
  one_div_pos.mpr (denom hb hn.ne')

theorem w_gt (hb : 2 ≤ b) (hn : 0 < n) : 1/(b:ℝ)^n < w b n :=
  one_div_lt_one_div_of_lt (denom hb hn.ne') (by linarith)

theorem w_lt (hb : 2 ≤ b) (hn : 0 < n) {j : ℕ} (hj : 0 < j) :
    w b (n+j) < w b n * (1/(b:ℝ))^j := by
  have hp := one_lt_pow₀ (one_lt hb) hj.ne'
  rw [w,w,div_pow,one_pow,one_div_mul_one_div]
  apply one_div_lt_one_div_of_lt (mul_pos (denom hb hn.ne') (by linarith))
  rw [pow_add,sub_mul,one_mul]
  linarith

theorem pref_step (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pref b f (n+1) = pref b f n + f (n+1) * w b (n+1) :=
  sum_range_succ _ _

theorem pref_congr (he : ∀ i ≤ n, f i = g i) : pref b f n = pref b g n := by
  apply sum_congr rfl
  intro i hi
  rw [he i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem series (hb : 2 ≤ b) (hf : ∀ i, f i < q) :
    HasSum (fun d => (f d:ℝ) * w b d) (value f b) := by
  simpa only [value,w,mul_one_div] using (converges hb (fun d => (hf d).le)).hasSum

theorem after (hb : 2 ≤ b) (hf : ∀ i, f i < q) (n : ℕ) :
    HasSum (fun j => (f (n+(j+1)):ℝ) * w b (n+(j+1))) (value f b - pref b f n) := by
  have h := (hasSum_nat_add_iff' (n+1)).mpr (series hb hf)
  refine h.congr_fun ?_
  intro j
  rw [show j+(n+1) = n+(j+1) by omega]

theorem gap (hb : 2 ≤ b) (hf : ∀ i, f i < b) (hn : 0 < n) :
    0 ≤ value f b - pref b f n ∧ value f b - pref b f n < w b n := by
  have hs := after hb hf n
  have bp := one_lt hb
  have h0 : (0:ℝ) < b := by linarith
  have ht := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/(b:ℝ))
    ((div_lt_one h0).mpr bp)).mul_left (((b:ℝ)-1)*w b n*(1/b))
  have eq : ((b:ℝ)-1)*w b n*(1/b)*(1-1/(b:ℝ))⁻¹ = w b n := by
    have : (b:ℝ)-1 ≠ 0 := by linarith
    field_simp
  rw [eq] at ht
  have lt (j : ℕ) : (f (n+(j+1)):ℝ)*w b (n+(j+1)) <
      ((b:ℝ)-1)*w b n*(1/b)*(1/(b:ℝ))^j := by
    have hl : (f (n+(j+1)):ℝ) ≤ (b:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hf _
    calc
      _ ≤ ((b:ℝ)-1)*w b (n+(j+1)) :=
        mul_le_mul_of_nonneg_right hl (w_pos hb (by omega)).le
      _ < ((b:ℝ)-1)*(w b n*(1/(b:ℝ))^(j+1)) :=
        mul_lt_mul_of_pos_left (w_lt hb hn (by omega)) (by linarith)
      _ = _ := by rw [pow_succ]; ring
  constructor
  · rw [← hs.tsum_eq]
    exact tsum_nonneg fun j => mul_nonneg (by positivity) (w_pos hb (by omega)).le
  · rw [← hs.tsum_eq,← ht.tsum_eq]
    exact Summable.tsum_lt_tsum (fun j => (lt j).le) (lt 0) hs.summable ht.summable

def scale (b n : ℕ) : ℝ := 1 / (b:ℝ)^n
def mass (b n : ℕ) : ℝ := ∑' j : ℕ, w b (n+(j+1))
def width (b q n : ℕ) : ℝ := ((q:ℝ) - 1) * mass b n

lemma scale_pos (hb : 2 ≤ b) (n : ℕ) : 0 < scale b n := by
  have : 0 < b := by omega
  unfold scale
  positivity

lemma scale_add (b n j : ℕ) : scale b (n+j) = scale b n * scale b j := by
  rw [scale,scale,scale,one_div_mul_one_div,pow_add]

lemma scale_succ (hb : 2 ≤ b) (n : ℕ) : b * scale b (n+1) = scale b n := by
  have : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [scale,scale,pow_succ]
  field_simp

lemma scale_anti (hb : 2 ≤ b) : Antitone (scale b) := by
  intro i j hij
  have : (0:ℝ) < b := by linarith [one_lt hb]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (one_lt hb).le hij)

lemma scale_small (hb : 2 ≤ b) :
    Filter.Tendsto (scale b) Filter.atTop (nhds 0) := by
  have : (0:ℝ) < b := by linarith [one_lt hb]
  change Filter.Tendsto (fun n => 1 / (b:ℝ)^n) Filter.atTop (nhds 0)
  simpa only [div_pow,one_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1/(b:ℝ))
      ((div_lt_one this).mpr (one_lt hb))

lemma w_est (hb : 2 ≤ b) (hn : 0 < n) :
    w b n ≤ 2 * scale b n ∧ w b n - scale b n ≤ 2 * scale b n ^ 2 := by
  have hb2 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h : (2:ℝ) ≤ (b:ℝ)^n := hb2.trans (by
    simpa using pow_le_pow_right₀ (one_lt hb).le hn)
  have h₁ := denom hb hn.ne'
  have h₂ : (0:ℝ) < (b:ℝ)^n := by linarith
  unfold w scale
  constructor <;> field_simp <;> linarith

lemma mass_sum (hb : 2 ≤ b) (n : ℕ) :
    HasSum (fun j => w b (n+(j+1))) (mass b n) := by
  have h := after hb (q:=2) (f:=fun _ => 1) (fun _ => by decide) n
  simp only [Nat.cast_one,one_mul] at h
  exact h.summable.hasSum

lemma mass_pos (hb : 2 ≤ b) (n : ℕ) : 0 < mass b n :=
  (mass_sum hb n).summable.tsum_pos (fun j => (w_pos hb (by omega)).le) 0 (w_pos hb (by omega))

lemma mass_step (hb : 2 ≤ b) (n : ℕ) : mass b n = w b (n+1) + mass b (n+1) := by
  unfold mass
  rw [(mass_sum hb n).summable.tsum_eq_zero_add]
  congr 1
  exact tsum_congr fun i => by rw [show n+(i+1+1)=n+1+(i+1) by omega]

lemma width_step (hb : 2 ≤ b) (q n : ℕ) :
    width b q n = ((q:ℝ)-1)*w b (n+1) + width b q (n+1) := by
  rw [width, width, mass_step hb n, mul_add]

lemma width_lt (hb : 2 ≤ b) (hn : 0 < n) : width b b n < w b n := by
  have h := gap hb (f:=fun _ => b-1) (fun _ => by omega) hn
  have hs := after hb (q:=b) (f:=fun _ => b-1) (fun _ => by omega) n
  rw [← hs.tsum_eq, tsum_mul_left] at h
  simpa only [width,mass,Nat.cast_sub (show 1 ≤ b by omega),Nat.cast_one] using h.2

lemma width_gt (hb : 2 ≤ b) (n : ℕ) : scale b n < width b b n := by
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  have hs := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/(b:ℝ))
    ((div_lt_one hp).mpr (one_lt hb))).mul_left (((b:ℝ)-1)*scale b (n+1))
  have eq : ((b:ℝ)-1)*scale b (n+1)*(1-1/(b:ℝ))⁻¹ = scale b n := by
    have : (b:ℝ)-1 ≠ 0 := by linarith [one_lt hb]
    unfold scale
    rw [pow_succ]
    field_simp
  rw [eq] at hs
  have ht := (mass_sum hb n).mul_left ((b:ℝ)-1)
  have h (i : ℕ) : ((b:ℝ)-1)*scale b (n+1)*(1/(b:ℝ))^i <
      ((b:ℝ)-1)*w b (n+(i+1)) := by
    rw [mul_assoc,div_pow,one_pow,← scale,← scale_add,show n+1+i=n+(i+1) by omega]
    exact mul_lt_mul_of_pos_left (w_gt hb (by omega)) (by linarith [one_lt hb])
  rw [width,← hs.tsum_eq,← ht.tsum_eq]
  exact hs.summable.tsum_lt_tsum (fun i => (h i).le) (h 0) ht.summable

lemma width_bound (hb : 2 ≤ b) (hq : 2 ≤ q) (hn : 0 < n) :
    width b q n ≤ 2*q*scale b n := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hm := mass_pos hb n
  have hu := (width_lt hb hn).le.trans (w_est hb hn).1
  unfold width at *
  have h₁ : mass b n ≤ 2*scale b n := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ q)]

lemma pref_error (hb : 2 ≤ b) (hf : ∀ i, f i < q) (n : ℕ) :
    0 ≤ value f b - pref b f n ∧ value f b - pref b f n ≤ width b q n := by
  have hs := after hb hf n
  have ht := (mass_sum hb n).mul_left ((q:ℝ)-1)
  rw [width,← hs.tsum_eq,← ht.tsum_eq]
  refine ⟨tsum_nonneg (fun i => mul_nonneg (by positivity) (w_pos hb (by omega)).le),
    hs.summable.tsum_le_tsum (fun i => ?_) ht.summable⟩
  apply mul_le_mul_of_nonneg_right _ (w_pos hb (by omega)).le
  rw [le_sub_iff_add_le]
  exact_mod_cast hf _


def Digits (q : ℕ) (a : Row) : Prop := a 0 = 0 ∧ ∀ i, a i < q

lemma as_bound (hb : 2 ≤ b) (hf : Digits q f) : Bound f b q :=
  ⟨hb,fun i => (hf.2 i).le⟩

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


end
end OppositeCarries
