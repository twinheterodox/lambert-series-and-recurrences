module
public import Typical.Windows

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

abbrev Index := ℕ × Label
def inside (m : ℕ) (i : Index) := slice (m+i.1) i.2
def stop (m : ℕ) (l : Label) := root m l + u m ^ 2 * low m l

variable (l : Label) (j : ℕ)

lemma scaled_drift :
    Tendsto (fun m => (root (m+j) l - v l)/u m) atTop (𝓝 (-3/7*v l^2*u j)) := by
  refine (((drift_limit l).comp (tendsto_add_atTop_nat j)).mul_const (u j)).congr' ?_
  filter_upwards with m
  simp only [Function.comp_apply,uadd m j]
  have a := up j
  have b := up m
  field_simp

lemma scaled_stop :
    Tendsto (fun m => (stop (m+j) l - v l)/u m) atTop (𝓝 (-3/7*v l^2*u j)) := by
  have h := (scaled_drift l j).add (((u_tends.mul_const (u j ^ 2)).mul
    ((low_limit l).comp (tendsto_add_atTop_nat j))))
  rw [zero_mul,zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards with m
  simp only [Function.comp_apply, stop, uadd m j]
  have b := up m
  field_simp
  ring

lemma same_label {j k : ℕ} (h : j < k) :
    ∀ᶠ m in atTop, stop (m+j) l < root (m+k) l := by
  have a : u k < u j := by linarith [anti (show j+1 ≤ k from h),step j,up (j+1)]
  have b : -3/7*v l^2*u j < -3/7*v l^2*u k :=
    mul_lt_mul_of_neg_left a (mul_neg_of_neg_of_pos (by norm_num) (pow_pos (v_range l).1 _))
  filter_upwards [(scaled_stop l j).eventually_lt (scaled_drift l k) b] with m hm
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right (up m)).mp hm)

lemma other_label {a b : Label} (h : v a < v b) (j k : ℕ) :
    ∀ᶠ m in atTop, stop (m+j) a < root (m+k) b :=
  ((end_limit a).comp (tendsto_add_atTop_nat j)).eventually_lt
    ((root_limit b).comp (tendsto_add_atTop_nat k)) h

lemma apart {a b : Index} (h : a ≠ b) :
    ∀ᶠ m in atTop, Disjoint (inside m a) (inside m b) := by
  have aux (a b : Index) (h : ∀ᶠ m in atTop, stop (m+a.1) a.2 < root (m+b.1) b.2) :
      ∀ᶠ m in atTop, Disjoint (inside m a) (inside m b) := by
    filter_upwards [h] with m hm
    unfold inside slice
    split
    · split
      · exact Set.disjoint_left.mpr fun x hx hy => not_lt.mpr hy.1 (hx.2.trans hm)
      · simp
    · simp
  rcases a with ⟨j,a⟩
  rcases b with ⟨k,b⟩
  rcases lt_trichotomy (v a) (v b) with e|e|e
  · exact aux _ _ (other_label e j k)
  · obtain rfl := v_unique a b e
    rcases lt_or_gt_of_ne (show j ≠ k from fun d => h (by rw [d])) with f|f
    · exact aux _ _ (same_label a f)
    · exact (aux (k,a) (j,a) (same_label a f)).mono fun _ he => he.symm
  · exact (aux (k,b) (j,a) (other_label e k j)).mono fun _ he => he.symm

lemma finite_apart (s : Finset Index) :
    ∀ᶠ m in atTop, Set.PairwiseDisjoint (↑s) (inside m) := by
  have h : ∀ᶠ m in atTop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (inside m i) (inside m j) := by
    apply (eventually_all_finset s).mpr
    intro i _
    apply (eventually_all_finset s).mpr
    intro j _
    by_cases e : i = j
    · simp [e]
    · exact (apart e).mono fun _ h _ => h
  exact h.mono fun _ a i hi j hj => a i hi j hj

end Typical
