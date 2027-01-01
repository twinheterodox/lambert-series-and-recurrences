module
public import LargeBases.Series

@[expose] public section
namespace Multiplicity
open Finset LargeBases
noncomputable section

def w (b n : ℕ) : ℝ := 1 / ((b:ℝ)^n - 1)
def pref (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ range (n+1), (f d:ℝ) * w b d

def Represents (b : ℕ) (x : ℝ) (f : ℕ → ℕ) : Prop :=
  f 0 = 0 ∧ (∀ d, f d < b) ∧ (Function.support f).Infinite ∧ value f b = x

variable {b m n : ℕ} {f g : ℕ → ℕ} {x : ℝ}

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

theorem series (hb : 2 ≤ b) (hf : ∀ i, f i < b) :
    HasSum (fun d => (f d:ℝ) * w b d) (value f b) := by
  simpa only [value,w,mul_one_div] using (converges hb (fun d => (hf d).le)).hasSum

theorem after (hb : 2 ≤ b) (hf : ∀ i, f i < b) (n : ℕ) :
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

theorem compare_at (hb : 2 ≤ b) (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (he : value f b = value g b) (ha : pref b f n = pref b g n) :
    f (n+1) ≤ g (n+1) := by
  have h₁ := (gap hb hf (Nat.succ_pos n)).1
  have h₂ := (gap hb hg (Nat.succ_pos n)).2
  rw [pref_step, ha, he] at h₁
  rw [pref_step] at h₂
  by_contra! h
  have hd : (g (n+1):ℝ) + 1 ≤ f (n+1) := by exact_mod_cast h
  nlinarith [mul_le_mul_of_nonneg_right hd (w_pos hb (Nat.succ_pos n)).le]

theorem unique (hb : 2 ≤ b) (hf : Represents b x f) (hg : Represents b x g) : f = g := by
  have eq := hf.2.2.2.trans hg.2.2.2.symm
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact hf.1.trans hg.1.symm
    | succ n =>
      have hp : pref b f n = pref b g n := pref_congr (fun j hj => ih j (by omega))
      exact le_antisymm (compare_at hb hf.2.1 hg.2.1 eq hp)
        (compare_at hb hg.2.1 hf.2.1 eq.symm hp.symm)

end
end Multiplicity
