module
public import Carries.Digits
public import Carries.Average

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

variable {y r : ℝ} {L P : ℕ}
def Rot (y : ℝ) (L : ℕ) := Function.Periodic (fun m : ℕ => Int.fract (2^m*y)) L

theorem rot_iff : Rot y L ↔ ∃ z : ℤ, (2^L-1)*y = (z:ℝ) := by
  constructor
  · intro h
    have h' : Int.fract (2^L*y) = Int.fract y := by simpa using h 0
    refine ⟨⌊2^L*y⌋-⌊y⌋,?_⟩
    rw [Int.fract,Int.fract] at h'
    push_cast
    linarith
  rintro ⟨z,h⟩ m
  change Int.fract (2^(m+L)*y) = Int.fract (2^m*y)
  have he : (2:ℝ)^(m+L)*y = 2^m*y + (((2:ℤ)^m*z:ℤ):ℝ) := by
    push_cast
    rw [pow_add, ← h]
    ring
  rw [he,Int.fract_add_intCast]

theorem Rot.mul (h : Rot y L) (hd : L ∣ P) : Rot y P := by
  obtain ⟨k,rfl⟩ := hd
  rw [mul_comm]
  exact Function.Periodic.nat_mul h k

theorem Rot.sub (hr : Rot r L) (hy : Rot y L) : Rot (r-y) L := by
  obtain ⟨a,ha⟩ := rot_iff.mp hr
  obtain ⟨b,hb⟩ := rot_iff.mp hy
  exact rot_iff.mpr ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem Rot.fract (hr : Rot r L) : Rot (Int.fract r) L := by
  apply hr.sub
  exact rot_iff.mpr ⟨((2:ℤ)^L-1)*⌊r⌋, by push_cast; rfl⟩

theorem weight_rot {d : ℕ} (hd : 0 < d) : Rot (weight d) d := by
  have he : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  exact rot_iff.mpr ⟨1,by rw [weight,Int.cast_one]; field_simp⟩

theorem value_rot {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d) (hp : ∀ d ∈ s, d ∣ P) :
    Rot (value s) P := by
  have hv (d) (hd : d ∈ s) := rot_iff.mp ((weight_rot (hs d hd)).mul (hp d hd))
  choose! z hz using hv
  refine rot_iff.mpr ⟨∑ d ∈ s, z d,?_⟩
  rw [value,mul_sum,Int.cast_sum]
  exact sum_congr rfl hz

theorem Rot.correct (hr : Rot r P) (hy : Rot y P) (hp : 0 < P) :
    ∃ C : ℕ, (C:ℝ) = (2^P-1)*Int.fract (r-y) ∧ (C:ℝ)+1 ≤ 2^P := by
  obtain ⟨z,hz⟩ := rot_iff.mp (hr.sub hy).fract
  have ht : 0 < (2:ℝ)^P-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
  have hn : 0 ≤ (z:ℝ) := hz ▸ mul_nonneg ht.le (Int.fract_nonneg _)
  have he : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast hn)
  refine ⟨z.toNat,he.trans hz.symm,?_⟩
  linarith [mul_le_of_le_one_right ht.le (Int.fract_lt_one (r-y)).le]

theorem Rot.repeatAt (h : Rot y P) (v u : ℕ) :
    Int.fract (2^(v*P+u)*y) = Int.fract (2^u*y) := by
  rw [Nat.add_comm]
  exact Function.Periodic.nat_mul h v u

theorem Rot.plus (h : Rot (r-y) P) {C : ℕ}
    (hc : (C:ℝ) = (2^P-1)*Int.fract (r-y)) (v u : ℕ) (hu : u < P) :
    Int.fract (2^(v*P+u)*(y-r) + q (P-u) * ((C:ℝ)+1)) =
      q (P-u)*(1-Int.fract (r-y)) := by
  have h' : Rot (y-r) P := by
    obtain ⟨z,hz⟩ := rot_iff.mp h
    exact rot_iff.mpr ⟨-z,by rw [Int.cast_neg, ← hz]; ring⟩
  rw [← Int.fract_fract_add, h'.repeatAt, Int.fract_fract_add, hc]
  have hq : q (P-u) * 2^P = 2^u := by
    rw [q_eq,one_div,inv_mul_eq_iff_eq_mul₀ (by positivity),← pow_add,Nat.sub_add_cancel hu.le]
  have he : 2^u*(y-r) + q (P-u)*((2^P-1)*Int.fract (r-y)+1) =
      q (P-u)*(1-Int.fract (r-y)) - (((2:ℤ)^u * ⌊r-y⌋:ℤ):ℝ) := by
    push_cast
    linear_combination Int.fract (r-y) * hq +
      (2:ℝ)^u * Int.fract_add_floor (r-y)
  rw [he,Int.fract_sub_intCast]
  apply Int.fract_eq_self.mpr
  refine ⟨mul_nonneg (q_pos _).le (sub_nonneg.mpr (Int.fract_lt_one _).le),?_⟩
  exact lt_of_le_of_lt (mul_le_of_le_one_right (q_pos _).le
    (sub_le_self _ (Int.fract_nonneg _))) ((q_le (show 1 ≤ P-u by omega)).trans_lt
      (by norm_num [q]))

end Carries
