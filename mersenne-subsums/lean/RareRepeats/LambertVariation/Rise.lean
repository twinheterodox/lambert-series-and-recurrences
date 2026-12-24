module

public import RareRepeats.LambertVariation.Expansion

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset

def shifted (b : ℕ) (f : ℕ → ℤ) (m i d : ℕ) : ℝ :=
  if d ∣ m + (i+1) then (f d:ℝ) / (b:ℝ)^(i+1) else 0

def reading (b : ℕ) (f : ℕ → ℤ) (m : ℕ) : ℝ :=
  ∑' i, (contribution f (m+(i+1)):ℝ) / (b:ℝ)^(i+1)

variable {f : ℕ → ℤ} {C b m d : ℕ}

theorem shifted_sum (hb : 2 ≤ b) (hf : ∀ d, |f d| ≤ C) (m : ℕ) :
    Summable (Function.uncurry (shifted b f m)) := by
  have hi : Function.Injective (fun p : ℕ × ℕ => (m+p.1,p.2)) := by
    intro x y h
    simpa [Prod.ext_iff] using h
  have h := ((cells_summable hb hf).comp_injective hi).mul_left ((b:ℝ)^m)
  refine h.congr ?_
  rintro ⟨i,d⟩
  have h0 : (b:ℝ) ≠ 0 := by positivity
  change (b:ℝ)^m * cell b f (m+i) d = shifted b f m i d
  simp only [cell,shifted,add_assoc,pow_add _ m]
  split
  · field_simp
  · rw [mul_zero]

theorem reading_eq (hb : 2 ≤ b) (hf : ∀ d, |f d| ≤ C) (m : ℕ) :
    reading b f m = ∑' d, ∑' i, shifted b f m i d := by
  rw [(shifted_sum hb hf m).tsum_comm]
  apply tsum_congr
  intro i
  let y := m+(i+1)
  have hd (d : ℕ) (h : d ∉ y.divisors) : shifted b f m i d = 0 :=
    ite_eq_right (fun h' => h (Nat.mem_divisors.mpr ⟨h',by unfold y; omega⟩))
  change _ = ∑' d, shifted b f m i d
  rw [tsum_eq_sum hd,contribution,Int.cast_sum,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun d h => (div_eq_mul_inv _ _).symm.trans
    (ite_eq_left (Nat.mem_divisors.mp h).1).symm

theorem column (hb : 2 ≤ b) (f : ℕ → ℤ) (m d : ℕ) :
    (∑' i, shifted b f m i d) = (b:ℝ)^(m%d) * ((f d:ℝ) / ((b:ℝ)^d-1)) := by
  have e : Function.Injective (fun i => m%d+i) := fun _ _ => Nat.add_left_cancel
  have z (i) (h : i ∉ Set.range (fun i => m%d+i)) : cell b f i d = 0 := by
    apply ite_eq_right
    intro hd
    have : d ≠ 0 := by rintro rfl; simp at hd
    have hl := Nat.le_of_dvd (Nat.succ_pos i) hd
    have ht := Nat.mod_lt m (Nat.pos_of_ne_zero this)
    exact h ⟨i - m%d,by dsimp; omega⟩
  rw [← (cell_sum hb f d).tsum_eq,← e.tsum_eq (f:=fun i => cell b f i d) (fun i hi => by_contra fun hn => hi (z i hn)),← tsum_mul_left]
  apply tsum_congr
  intro i
  have hd : d ∣ m+(i+1) ↔ d ∣ m%d+i+1 := by
    conv => lhs; rhs; lhs; rw [← Nat.mod_add_div m d]
    rw [add_right_comm,← add_assoc (m%d) i, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right d (m/d))]
  have h0 : (b:ℝ) ≠ 0 := by positivity
  simp only [shifted,cell,hd,add_assoc,pow_add _ (m%d)]
  split
  · field_simp
  · rw [mul_zero]

theorem reading_rise (hb : 2 ≤ b) (hf : ∀ d, |f d| ≤ C) (hn : ∀ d, 0 ≤ f d)
    (hi : {d | f d ≠ 0}.Infinite) (hm : 0 < m) :
    reading b f 0 < reading b f m := by
  rw [reading_eq hb hf,reading_eq hb hf]
  obtain ⟨d,hd,hdm⟩ := hi.exists_gt m
  refine Summable.tsum_lt_tsum (i:=d) ?_ ?_ (shifted_sum hb hf 0).prod_symm.prod
    (shifted_sum hb hf m).prod_symm.prod
  · intro e
    change (∑' i, shifted b f 0 i e) ≤ ∑' i, shifted b f m i e
    rw [column hb,column hb,Nat.zero_mod,pow_zero,one_mul]
    have h1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    exact le_mul_of_one_le_left (div_nonneg (by exact_mod_cast hn e)
      (sub_nonneg.mpr (one_le_pow₀ h1))) (one_le_pow₀ h1)
  · change (∑' i, shifted b f 0 i d) < ∑' i, shifted b f m i d
    rw [column hb,column hb,Nat.zero_mod,pow_zero,one_mul,Nat.mod_eq_of_lt hdm]
    have h1 : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have h2 : 0 < f d := lt_of_le_of_ne (hn _) (Ne.symm hd)
    exact lt_mul_of_one_lt_left (div_pos (by exact_mod_cast h2)
      (sub_pos.mpr (one_lt_pow₀ h1 (by omega)))) (one_lt_pow₀ h1 hm.ne')

end LambertVariation
