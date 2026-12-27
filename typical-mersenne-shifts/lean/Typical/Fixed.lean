module
public import Typical.Moving

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

lemma fixed_speed {x y c : ℝ} {m n d : ℕ} {l : Label} (hx : x ∈ shifts) (hy : y ∈ shifts)
    (hm : 4 ≤ m) (hn : 4 ≤ n) (hu : u m ≤ c/2) (hd : u d < c/2)
    (ha : visit x c m l) :
    u d ^ 2 ≤ sec (x*u m) (y*u n) (code l) := by
  have h : ∃ i < d, code l i = true := by
    by_contra! he
    have p := (qwt.bounds (code l) d).2
    have a : pre q (code l) d = 0 := sum_eq_zero fun i hi => by
      simp [pick,he i (mem_range.mp hi)]
    have b : tail q d = u d := by
      simpa [q,add_assoc,add_comm 1] using (qwt.tailSum d).unique (by
        simpa [q,add_assoc,add_comm 1] using usum d : HasSum (fun j => q (d+j)) (u d))
    rw [a,b,← val0] at p
    linarith [(visit_step hx hm ha).2]
  obtain ⟨i,hi,he⟩ := h
  let f := fun i => w (x*u m) i * w (y*u n) i
  have hw : Weights f :=
    ⟨fun i => mul_pos (wp (small hx m).2 _) (wp (small hy n).2 _),
      (sec_est (by norm_num) (short_shift hx hm) (short_shift hy hn) (code l)).1⟩
  apply le_trans _ ((hw.selected (code l)).le_tsum i (fun j _ => (hw.pick_range _ j).1))
  simp only [pick,he,↓reduceIte,sq]
  have k := anti (show i+1 ≤ d from hi)
  exact mul_le_mul (k.trans (wu (dom (by norm_num) (short_shift hx hm)) _))
    (k.trans (wu (dom (by norm_num) (short_shift hy hn)) _))
    (up _).le (wp (small hx m).2 _).le

lemma multiscale {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : 2*y ≤ 3*x)
    (hyx : 2*x ≤ 3*y) (m n : ℕ) :
    |x-y| * max (u m) (u n) ≤ 2 * |x*u m-y*u n| := by
  have h {x y : ℝ} {m n : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : 2*y ≤ 3*x) (hm : m < n) :
      |x-y| * max (u m) (u n) ≤ 2 * |x*u m-y*u n| := by
    rw [max_eq_left (anti hm.le)]
    have k := mul_le_mul_of_nonneg_left (anti (show m+1 ≤ n from hm)) hy.le
    rw [← abs_of_pos (up m),← abs_mul,abs_of_pos (up m)]
    have a := mul_le_mul_of_nonneg_right hxy (up m).le
    have b := congrArg (y * ·) (step m)
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))
    exact abs_le.mpr ⟨by linarith,by linarith [mul_pos hx (up m)]⟩
  rcases lt_trichotomy m n with a|rfl|a
  · exact h hx hy hxy a
  · rw [max_self,← sub_mul,abs_mul,abs_of_pos (up m)]
    linarith [mul_nonneg (abs_nonneg (x-y)) (up m).le]
  · rw [abs_sub_comm x y,max_comm,abs_sub_comm (x*u m)]
    exact h hy hx hyx a

lemma fixed_thin {c : ℝ} {S : Set ℝ} (hc : 0 < c)
    (hs : ∀ x ∈ S, ∀ y ∈ S, 2*y ≤ 3*x) : thin {t ∈ S | often t c} := by
  obtain ⟨d,hd⟩ := (u_tends.eventually (gt_mem_nhds (half_pos hc))).exists
  let P (m : ℕ) := 4 ≤ m ∧ u m ≤ c/2
  have hP : ∀ᶠ m in atTop, P m := (eventually_ge_atTop 4).and
    (u_tends.eventually (ge_mem_nhds (half_pos hc)))
  let E (i : Index) := {t ∈ S | t ∈ shifts ∧ i.1 = 0 ∧ ∃ m, P m ∧ visit t c m i.2}
  have a := sq_pos_of_pos (up d)
  apply cover_thin E (by positivity : 0 ≤ 4/u d^2)
  · rintro t ⟨ht,h⟩ bad
    have q : {i | ¬ t ∈ E i}ᶜ.Finite := bad
    obtain ⟨l,hl,he⟩ := ((cover_visits h P hP).and_eventually
      (show ∀ᶠ l in cofinite, l ∉ Prod.snd '' {i | ¬ t ∈ E i}ᶜ by
        exact eventually_cofinite.mpr (by simp only [not_not,Set.ofPred_mem_eq]; exact q.image Prod.snd))).exists
    exact he ⟨(0,l),fun hn => hn ⟨ht,h.1,rfl,hl⟩,rfl⟩
  rintro ⟨i,l⟩ x ⟨xs,hx,hi,m,⟨hm,hu⟩,ha⟩ y ⟨ys,hy,_,n,⟨hn,_⟩,hb⟩
  change i = 0 at hi
  subst i
  have b := fixed_speed hx hy hm hn hu hd ha
  have r := visit_dist hx hy hm hn ha hb
  rw [sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (a.le.trans b)] at r
  have k := multiscale hx.1 hy.1 (hs x xs y ys) (hs y ys x xs) m n
  change _ ≤ 4/u d^2 * (u 0 * u l.1 ^ 2)
  rw [u_zero,one_mul,div_mul_eq_mul_div,le_div_iff₀ a]
  apply le_of_mul_le_mul_right _ (lt_of_lt_of_le (up m) (le_max_left _ (u n)))
  linarith only [mul_le_mul_of_nonneg_right k a.le,r,
    mul_le_mul_of_nonneg_left b (abs_nonneg (x*u m-y*u n))]

end Typical
