module
public import Typical.Centers

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def low (m : ℕ) (l : Label) :=
  root m l * q l.1 ^ 2 * (2/3 - 4*u m) / (1/3 + 4*u m)

def high (m : ℕ) (l : Label) :=
  (root m l + 16*u m^2) * q l.1 ^ 2 * (2/3 + 4*u m) / (1/3 - 4*u m)

def core (m : ℕ) (l : Label) :=
  Set.Ico (root m l) (root m l + u m^2 * low m l)

def topWidth (m : ℕ) (l : Label) := if root m l < 2 then high m l else 0

variable {m : ℕ} (hm : 5 ≤ m) (l : Label) {t : ℝ}

include hm

lemma event_test (ht : t ∈ shifts) :
    ∃ c ∈ Set.Icc (1/3-4*u m) (1/3+4*u m),
      (t ∈ event m l ↔ root m l ≤ t ∧
        (t - root m l) * c * u m < gap (t * u m) (m+l.1)) := by
  have h : t ∈ Set.Icc (0:ℝ) 4 := ⟨ht.1.le,by linarith [ht.2]⟩
  obtain ⟨c,hc,e⟩ := speed hm l h (root_spec hm l).1
  rw [(root_spec hm l).2] at e
  refine ⟨c,hc,?_⟩
  have b : 0 < u m * c := mul_pos (up _) (by linarith [tiny hm,hc.1])
  change t ∈ shifts ∧ (atLabel m l t - _ < 1 ∧ 1 ≤ atLabel m l t) ↔ _
  constructor
  · rintro ⟨_,h1,h2⟩
    refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left ?_ b),by linarith⟩
    linarith
  · rintro ⟨a,h1⟩
    exact ⟨ht,by linarith,by linarith [mul_nonneg (sub_nonneg.mpr a) b.le]⟩

lemma upper_bound (ht : t ∈ event m l) :
    t ∈ Set.Icc (root m l) (root m l + u m^2 * topWidth m l) := by
  obtain ⟨c,⟨hc,_⟩,h⟩ := event_test hm l ht.1
  obtain ⟨a,e⟩ := h.mp ht
  have b := tiny hm
  have p := up m
  have tp := ht.1.1
  have tt := ht.1.2
  have g := (gap_est (by linarith : 4*u m ≤ 1)
    (scaled (show t ∈ Set.Icc (0:ℝ) 4 from ⟨tp.le,by linarith⟩) m) (m+l.1)).2
  rw [q_shift] at g
  have k : (t - root m l) * (1/3 - 4*u m) ≤
      t * u m^2 * q l.1 ^ 2 * (2/3+4*u m) := by
    apply le_of_mul_le_mul_right _ p
    linarith only [e,g,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (sub_nonneg.mpr a)) p.le]
  have c1 : 0 ≤ 2/3+4*u m := by linarith
  have qq : q l.1 ^ 2 ≤ 1 := pow_le_one₀ (up _).le (u_le _)
  have r : t * u m^2 * q l.1 ^ 2 * (2/3+4*u m) ≤ 2 * u m^2 := by
    calc
      _ ≤ 2 * u m^2 * 1 * 1 := by
        gcongr
        · linarith
      _ = _ := by ring
  have h16 : t ≤ root m l + 16*u m^2 := by
    nlinarith only [k.trans r,a,sq_nonneg (u m),
      mul_nonneg (sub_nonneg.mpr a) (by linarith : 0 ≤ 1/3-4*u m-1/8)]
  refine ⟨a,?_⟩
  rw [topWidth,ite_eq_left (a.trans_lt tt),high,← sub_le_iff_le_add',← mul_div_assoc,
    le_div_iff₀ (by linarith : 0 < 1/3-4*u m)]
  exact k.trans (by
    linarith only [mul_le_mul_of_nonneg_right h16
      (mul_nonneg (mul_nonneg (sq_nonneg (u m)) (sq_nonneg (q l.1))) c1)])

lemma lower_bound (ht : t ∈ core m l) (ht2 : t < 2) : t ∈ event m l := by
  have ht0 := (root_pos hm l).trans_le ht.1
  obtain ⟨c,⟨_,hc⟩,h⟩ := event_test hm l (show t ∈ shifts from ⟨ht0,ht2⟩)
  apply h.mpr
  refine ⟨ht.1,?_⟩
  have b := tiny hm
  have p := up m
  have g := (gap_est (by linarith : 4*u m ≤ 1)
    (scaled (show t ∈ Set.Icc (0:ℝ) 4 from ⟨ht0.le,by linarith⟩) m) (m+l.1)).1
  rw [q_shift] at g
  have r := ht.2
  rw [low,← sub_lt_iff_lt_add',← mul_div_assoc,lt_div_iff₀ (by linarith)] at r
  have k := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.1)
  have e := mul_le_mul_of_nonneg_right ht.1 (mul_nonneg
    (mul_nonneg (sq_nonneg (u m)) (sq_nonneg (q l.1))) (by linarith : 0 ≤ 2/3-4*u m))
  apply lt_of_lt_of_le _ g
  linarith only [mul_lt_mul_of_pos_right (k.trans_lt r) p,mul_le_mul_of_nonneg_right e p.le]

end Typical
