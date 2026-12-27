module
public import Typical.Moments

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def sec (s t : ℝ) (A : Bits) := mass (fun i => w s i * w t i) A
def curve (s : ℝ) (A : Bits) := mass (fun i => q i ^ 2 * w s i) A

variable {b s t : ℝ} {A : Bits}

lemma wb (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (i : ℕ) :
    w s i ≤ (1+b) * q i := by
  apply (w_bound hs (by linarith) i).trans
  exact mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by linarith : 0 < 2 - b)).mpr (by nlinarith [hs.1.trans hs.2])) (up _).le

lemma dom (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) : s ∈ Set.Ico (0:ℝ) 2 :=
  ⟨hs.1,by linarith [hs.2]⟩

lemma sec_est (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (ht : t ∈ Set.Icc 0 b) (A : Bits) :
    Summable (fun i => w s i * w t i) ∧
    1/3 - (1-value 0 A)^2 ≤ sec s t A ∧ sec s t A ≤ 1/3+b := by
  have a (i : ℕ) : q i ^ 2 ≤ w s i * w t i := by
    rw [sq]
    exact mul_le_mul (wu (dom hb hs) _) (wu (dom hb ht) _) (up _).le (wp (dom hb hs).2 _).le
  have c (i : ℕ) : w s i * w t i ≤ (1+3*b) * q i ^ 2 := by
    apply (mul_le_mul (wb hb hs i) (wb hb ht i) (wp (dom hb ht).2 _).le
      ((wp (dom hb hs).2 _).le.trans (wb hb hs i))).trans
    rw [← sq,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1.trans hs.2]) (sq_nonneg _)
  obtain ⟨h,l,r⟩ := moment_bound (by decide : 2 ≤ 2) a c A
  norm_num at l r
  exact ⟨h,sub_le_iff_le_add.mpr l,by unfold sec; linarith⟩

lemma sec_eq (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (ht : t ∈ Set.Icc 0 b) (A : Bits) :
    value s A - value t A = (s-t) * sec s t A := by
  have h := (wt (dom hb hs)).selected A
  have k := (wt (dom hb ht)).selected A
  change mass (w s) A - mass (w t) A = _
  rw [sec,← mass_mul,mass,mass,mass,← h.tsum_sub k]
  apply tsum_congr
  intro i
  unfold pick
  split
  · have a := one_div_pos.mp (wp (dom hb hs).2 i)
    have c := one_div_pos.mp (wp (dom hb ht).2 i)
    unfold w
    field_simp
    ring
  · simp

lemma curve_est (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (A : Bits) :
    1/7 - (1-value 0 A)^2 ≤ curve s A ∧ curve s A ≤ 1/7+b := by
  have a (i : ℕ) : q i ^ 3 ≤ q i ^ 2 * w s i := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (wu (dom hb hs) _) (sq_nonneg _)
  have c (i : ℕ) : q i ^ 2 * w s i ≤ (1+b) * q i ^ 3 := by
    rw [pow_succ _ 2,mul_left_comm (1+b)]
    exact mul_le_mul_of_nonneg_left (wb hb hs i) (sq_nonneg _)
  obtain ⟨_,l,r⟩ := moment_bound (by decide : 2 ≤ 3) a c A
  norm_num at l r
  exact ⟨sub_le_iff_le_add.mpr l,by unfold curve; linarith [hs.1.trans hs.2]⟩

lemma sec_zero (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (A : Bits) :
    sec s 0 A - sec 0 0 A = s * curve s A := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 b := ⟨le_rfl,hs.1.trans hs.2⟩
  have f {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
      Summable (pick (fun i => w x i * w y i) A) :=
    Weights.selected ⟨fun _ => mul_pos (wp (dom hb hx).2 _) (wp (dom hb hy).2 _),
      (sec_est hb hx hy A).1⟩ A
  rw [sec,sec,curve,← mass_mul,mass,mass,mass,← (f hs h0).tsum_sub (f h0 h0)]
  apply tsum_congr
  intro i
  unfold pick
  split
  · simp only [w0]
    unfold q
    linarith only [congrArg (fun z => z * u (i+1)) (w_id (dom hb hs).2 i)]
  · simp

lemma expansion (hb : b ≤ 1) (hs : s ∈ Set.Icc 0 b) (A : Bits) :
    value s A = value 0 A + s * sec 0 0 A + s^2 * curve s A := by
  have h0 : (0:ℝ) ∈ Set.Icc 0 b := ⟨le_rfl,hs.1.trans hs.2⟩
  linarith only [sec_eq hb hs h0 A,congrArg (fun x => s * x) (sec_zero hb hs A)]

end Typical
