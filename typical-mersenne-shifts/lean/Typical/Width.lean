module
public import Typical.Expansion

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

variable {b s : ℝ}

lemma w_error (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (i : ℕ) :
    w s i - q i ∈ Set.Icc (s * q i ^ 2) (s * (1+b) * q i ^ 2) := by
  have h := dom hb hs
  have a := mul_nonneg hs.1 (up (i+1)).le
  have l := mul_le_mul_of_nonneg_left (wu h i) a
  have r := mul_le_mul_of_nonneg_left (wb hb hs i) a
  unfold q at *
  constructor <;> linarith [w_id h.2 i]

lemma tail_error (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (i : ℕ) :
    tail (w s) i - u i ∈ Set.Icc (s * (u i ^ 2 / 3)) (s * (1+b) * (u i ^ 2 / 3)) := by
  have h := (wt (dom hb hs)).tailSum i
  have h1 : HasSum (fun j => q (i+j)) (u i) := by
    simpa [q,add_assoc,add_comm 1] using usum i
  have h2 : HasSum (fun j => q (i+j) ^ 2) (u i ^ 2 / 3) := by
    have a := qgeom i 2 (by decide)
    norm_num at a
    exact a
  exact ⟨hasSum_le (fun j => (w_error hb hs (i+j)).1) (h2.mul_left _) (h.sub h1),
    hasSum_le (fun j => (w_error hb hs (i+j)).2) (h.sub h1) (h2.mul_left _)⟩

lemma gap_est (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (n : ℕ) :
    gap s n ∈ Set.Icc (s * q n ^ 2 * (2/3-b)) (s * q n ^ 2 * (2/3+b)) := by
  have h := tail_error hb hs (n+1)
  have l := w_error hb hs n
  have a := mul_nonneg (mul_nonneg hs.1 (hs.1.trans hs.2)) (sq_nonneg (q n))
  unfold gap
  unfold q at *
  constructor <;> linarith only [h.1,h.2,l.1,l.2,a]

lemma value_range (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (A : Bits) :
    value s A ∈ Set.Icc (value 0 A) (value 0 A + s * (1/3+b)) := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 b := ⟨le_rfl,hs.1.trans hs.2⟩
  have h := sec_eq hb hs h0 A
  have a := mul_le_mul_of_nonneg_left (sec_est hb hs h0 A).2.2 hs.1
  constructor
  · rw [val0]
    exact mass_le qwt.sum (wt (dom hb hs)).sum (wu (dom hb hs)) A
  · linarith

lemma loss_near {n : ℕ} {A : Bits} {y : ℝ}
    (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (h : loss s y n A) :
    y - value 0 A ≤ s * (1/3+b) := by
  linarith [(value_range hb hs A).2,h.2]

lemma regular {t : ℝ} (ht : t ∈ shifts) {m : ℕ} (hm : 4 ≤ m) :
    0 < u m ∧ u m ≤ 1/16 ∧ 2 * u m ≤ 1 ∧ t * u m ∈ Set.Icc 0 (2 * u m) := by
  have a := anti hm
  norm_num [show u 4 = 1/16 by norm_num [u]] at a
  exact ⟨up m,a,by linarith, mul_nonneg ht.1.le (up _).le,
    mul_le_mul_of_nonneg_right ht.2.le (up _).le⟩

lemma near_one {t : ℝ} (ht : t ∈ shifts) {m : ℕ} (hm : 4 ≤ m)
    {n : ℕ} {A : Bits} (h : loss (t*u m) 1 n A) :
    1 - value 0 A < u m := by
  obtain ⟨a,c,d,e⟩ := regular ht hm
  have r := (loss_near d e h).trans
    (mul_le_mul_of_nonneg_right e.2 (by linarith : 0 ≤ 1/3+2*u m))
  nlinarith

end Typical
