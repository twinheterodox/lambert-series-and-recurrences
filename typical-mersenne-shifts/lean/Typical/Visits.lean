module
public import Typical.Cover

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def code (l : Label) := word l.1 l.2
def visit (t y : ℝ) (m : ℕ) (l : Label) := loss (t*u m) y l.1 (code l)

def often (t y : ℝ) := t ∈ shifts ∧ y ∈ Set.Ioc (0:ℝ) 1 ∧
  ∃ᶠ m in atTop, ∃ l, visit t y m l

lemma hits {t y : ℝ} (ht : t ∈ shifts) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (h : ¬ ∀ᶠ m in atTop, uniqueInfinite t (y * u m)) : often t y := by
  refine ⟨ht,hy,?_⟩
  apply (show ∃ᶠ m in atTop, ¬uniqueInfinite t (y*u m) from by
    exact not_eventually.mp h).mono
  intro m hm
  have h' : ¬ ∃ A, endless A ∧ value t A = y*u m := by
    rintro ⟨A,a,b⟩
    exact hm ⟨A,a,b,fun _ e => injective ht (e.trans b.symm)⟩
  obtain ⟨n,A,hA,ha⟩ := (scale_loss ht m hy).mp h'
  obtain ⟨r,hr,rfl⟩ := has_word hA
  exact ⟨⟨n,r,hr⟩,ha⟩

variable {t y : ℝ} {m : ℕ} {l : Label}

lemma short_shift (ht : t ∈ shifts) (hm : 4 ≤ m) :
    t*u m ∈ Set.Icc (0:ℝ) (1/8) := by
  obtain ⟨_,a,_,b,c⟩ := regular ht hm
  exact ⟨b,by linarith⟩

lemma visit_bound (ht : t ∈ shifts) (hm : 4 ≤ m) (hv : visit t y m l) :
    value (t*u m) (code l) - y ∈ Set.Icc 0 (2 * u m * u l.1 ^ 2) := by
  have h := (gap_est (by norm_num) (short_shift ht hm) l.1).2
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2.le (up m).le)
    (sq_nonneg (q l.1))
  have a := mul_nonneg (up m).le (sq_nonneg (u (l.1+1)))
  unfold q at *
  rw [step l.1]
  exact ⟨sub_nonneg.mpr hv.2,by linarith only [hv.1,h,k,a]⟩

lemma visit_step (ht : t ∈ shifts) (hm : 4 ≤ m) (hv : visit t y m l) :
    value 0 (code l) < y ∧ y - value 0 (code l) ≤ u m := by
  have hs := short_shift ht hm
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/8) := by constructor <;> norm_num
  have a := (gap_est (by norm_num) hs l.1).2
  have b := sec_eq (by norm_num) hs h0 (code l)
  have c := (sec_est (by norm_num) hs h0 (code l)).1
  let f := fun i => w (t*u m) i * w 0 i
  have hw : Weights f :=
    ⟨fun i => mul_pos (wp (small ht m).2 _) (wp (by norm_num) _), c⟩
  have low : q l.1 ^ 2 ≤ sec (t*u m) 0 (code l) := by
    apply le_trans _ ((hw.selected (code l)).le_tsum l.1
      (fun i _ => (hw.pick_range _ i).1))
    rw [pick,show code l l.1 = true from (word_last l.2.isLt).1,sq]
    simp only [↓reduceIte]
    exact mul_le_mul (wu (dom (by norm_num) hs) _) (wu (dom (by norm_num) h0) _)
      (up _).le (wp (small ht m).2 _).le
  have hp := (small ht m).1
  have hd := mul_pos hp (sq_pos_of_pos (show 0 < q l.1 from up _))
  have h := loss_near (by norm_num) hs hv
  constructor
  · linarith only [mul_le_mul_of_nonneg_left low hp.le,hd,a,b,hv.1]
  · linarith only [h,mul_le_mul_of_nonneg_right ht.2.le (up m).le,up m]

lemma no_repeat (ht : t ∈ shifts) (y : ℝ) (l : Label) :
    ∀ᶠ m in atTop, ¬ visit t y m l := by
  by_cases h : value 0 (code l) < y
  · filter_upwards [eventually_ge_atTop 4,
      u_tends.eventually (gt_mem_nhds (sub_pos.mpr h))] with m hm he hv
    exact not_lt.mpr (visit_step ht hm hv).2 he
  · filter_upwards [eventually_ge_atTop 4] with m hm hv
    exact h (visit_step ht hm hv).1

lemma cover_visits (h : often t y) (P : ℕ → Prop) (hp : ∀ᶠ m in atTop, P m) :
    ∃ᶠ l in cofinite, ∃ m, P m ∧ visit t y m l := by
  intro c
  have a : {l | ¬ ∃ m, P m ∧ visit t y m l}ᶜ.Finite := c
  obtain ⟨m,⟨⟨l,hv⟩,hm⟩,hn⟩ := ((h.2.2.and_eventually hp).and_eventually
    (a.eventually_all.mpr fun l _ => no_repeat h.1 y l)).exists
  exact hn l (fun k => k ⟨m,hm,hv⟩) hv

end Typical
