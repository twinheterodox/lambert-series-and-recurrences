module
public import NormalLambert.Interior
@[expose] public section
namespace NormalLambert
open LargeBases Filter Finset
open scoped Classical Topology
noncomputable section

variable {a c f g : Row} {n i j k q b m : ℕ} {x y : ℝ}

lemma pref_limit (hb : 2 ≤ b) (ha : Digits k a) :
    Tendsto (pref b a) atTop (𝓝 (value a b)) :=
  (series hb ha.2).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma width_limit (hb : 2 ≤ b) (hk : 2 ≤ k) :
    Tendsto (width b k) atTop (𝓝 0) := by
  have h := (scale_small hb).const_mul (2*(k:ℝ))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => ?_) ?_
  · exact mul_nonneg (by linarith [one_lt hk] : 0 ≤ (k:ℝ)-1) (mass_pos hb i).le
  · filter_upwards [eventually_gt_atTop 0] with i hi
    exact width_bound hb hk hi

lemma fit (hb : 2 ≤ b) (_hk : 2 ≤ k) (ha : Digits b a) (hc : Digits k c)
    (he : enters b n x a c) : cut n a ∈ options b k x n (cut n c) := by
  have hd := pref_error hb hc.2 n
  have e : width b (b*k) n = width b b n + b * width b k n := by
    unfold width
    push_cast
    ring
  refine mem_filter.mpr ⟨ha.mem n,?_⟩
  rw [pref_cut,pref_cut]
  have hp := Nat.cast_nonneg (α:=ℝ) b
  constructor <;> linarith [he.1,he.2,mul_nonneg hp hd.1,mul_le_mul_of_nonneg_left hd.2 hp]

lemma next_gap (hb : 2 ≤ b) (_ha : Digits b a) (he : enters b n x a c)
    (h : ¬ ∃ j < b, enters b (n+1) x (Function.update a (n+1) j) c) :
    ∃ j < b, |x - b*value c b - (pref b a n + j*w b (n+1))| ≤ 2 * scale b (n+1)^2 := by
  have h₁ := he.2
  rw [width_step hb] at h₁
  obtain ⟨j,hj,hl,hu⟩ := tile (show 0 < b by omega) (w_pos hb (Nat.succ_pos n))
    le_rfl he.1 (h₁.trans (by linarith [width_lt hb (Nat.succ_pos n)]))
  have hm : width b b (n+1) < x - b*value c b - pref b a n - j*w b (n+1) := by
    by_contra! hp
    apply h
    exact ⟨j,hj,by rw [enters,pref_write,← sub_sub]; exact ⟨hl,hp⟩⟩
  have hj' : j+1 < b := by
    by_contra! hp
    have h₂ : (b:ℝ)-1 ≤ j := by
      rw [sub_le_iff_le_add]
      exact_mod_cast hp
    linarith [mul_le_mul_of_nonneg_right h₂ (w_pos hb (Nat.succ_pos n)).le]
  refine ⟨j+1,hj',?_⟩
  rw [abs_le]
  push_cast
  constructor <;> linarith [width_gt hb (n+1),(w_est hb (Nat.succ_pos n)).2,
    sq_nonneg (scale b (n+1))]

lemma failure (hb : 2 ≤ b) (hk : 2 ≤ k) (ha : Digits b a) (hc : Digits k c)
    (he : enters b m x a c) (hne : ¬ ∃ d, Digits b d ∧ value (joinRow b d c) b = x) :
    ∃ n ≥ m, ∃ p ∈ options b k x n (cut n c), ∃ j < b,
      |x - b*value c b - (pref b p n + j*w b (n+1))| ≤ 2 * scale b (n+1)^2 := by
  by_contra h
  have congr (n d e) (_ : Digits b d) (_ : Digits b e) (heq : cut n d = cut n e) :
      enters b n x d c → enters b n x e c := by
    unfold enters
    rw [pref_congr (b:=b) (cut_eq.mp heq)]
    exact id
  have step (n : ℕ) (hn : n ≥ m) (d : Row) (hd : Digits b d) (h₁ : enters b n x d c) :
      ∃ j < b, enters b (n+1) x (Function.update d (n+1) j) c := by
    by_contra h₂
    obtain ⟨j,hj,hj'⟩ := next_gap hb hd h₁ h₂
    exact h ⟨n,hn,_,fit hb hk hd hc h₁,j,hj,by rw [pref_cut];exact hj'⟩
  obtain ⟨d,hd,_,hd'⟩ := path (fun i e => enters b i x e c) ha he congr step
  apply hne
  refine ⟨d,hd,?_⟩
  rw [value_join hb hd hc]
  have h₁ := tendsto_const_nhds (x:=x - b*value c b) |>.sub (pref_limit hb hd)
  have h₂ := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (width_limit hb hb) (f:=fun n => x - b*value c b - pref b d n)
    ((eventually_ge_atTop m).mono fun i hi => (hd' i hi).1)
    ((eventually_ge_atTop m).mono fun i hi => (hd' i hi).2)
  linarith [tendsto_nhds_unique h₁ h₂]

end
end NormalLambert
