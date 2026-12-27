module
public import Subsum.Radius

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {α : Type*} {S : Finset α} {p : α → ℝ} {r u₀ c : ℝ}

theorem packed (hu : 0 < u₀) (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u₀ ≤ |p a - p b|)
    (hr : 0 ≤ r) (hp : ∀ a ∈ S, |p a - c| ≤ r) : (#S:ℝ) * u₀ ≤ 2*r + u₀ := by
  let k (a : α) := ⌊(p a - c + r)/u₀⌋₊
  have hk (a) (ha : a ∈ S) : (k a:ℝ)*u₀ ≤ p a - c + r ∧
      p a - c + r < (k a + 1:ℝ)*u₀ := by
    have hn := (abs_le.mp (hp a ha)).1
    exact ⟨(le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg (by linarith) hu.le)),
      (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)⟩
  have h : #S ≤ #(range (⌊(2*r)/u₀⌋₊+1)) := by
    refine card_le_card_of_injOn k ?_ ?_
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hu).mpr
        (by linarith [(hk a ha).1,(abs_le.mp (hp a ha)).2]))))
    · intro a ha b hb he
      by_contra hn
      have hx := hk a ha
      rw [he] at hx
      exact (hd a ha b hb hn).not_gt (abs_lt.mpr (by constructor <;> linarith [hk b hb]))
  rw [card_range] at h
  have h' : (#S:ℝ) ≤ (⌊(2*r)/u₀⌋₊:ℝ)+1 := by exact_mod_cast h
  have hh := (le_div_iff₀ hu).mp (Nat.floor_le (by positivity : 0 ≤ 2*r/u₀))
  linarith [mul_le_mul_of_nonneg_right h' hu.le]

theorem periodic_packed (hu : 0 < u₀) (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → u₀ ≤ |p a - p b|)
    (hw : ∀ a ∈ S, ∀ b ∈ S, |p a - p b| ≤ 1) (hr : 0 ≤ r)
    (hp : ∀ a ∈ S, ∃ z : ℤ, |2*(p a - c) - z| ≤ 2*r) :
    (#S:ℝ) * u₀ ≤ 32*r + 8*u₀ := by
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp only [h,card_empty,Nat.cast_zero,zero_mul]; positivity
  by_cases hl : 1/4 ≤ r
  · linarith [packed (c:=p a) hu hd (by norm_num : (0:ℝ) ≤ 1) (fun b hb => hw b hb a ha)]
  obtain ⟨z,hz⟩ := hp a ha
  let cell (k : ℤ) := S.filter (fun b => |p b - (p a + k/2)| ≤ 2*r)
  have cover : S ⊆ (Icc (-3) (3:ℤ)).biUnion cell := by
    intro b hb
    obtain ⟨w,hw'⟩ := hp b hb
    have he : |(w:ℝ) - z| ≤ 3 := by
      rw [abs_le] at hz hw' ⊢
      constructor <;> linarith [abs_le.mp (hw b hb a ha)]
    refine mem_biUnion.mpr ⟨w-z,mem_Icc.mpr ?_,mem_filter.mpr ⟨hb,?_⟩⟩
    · rw [abs_le] at he
      exact_mod_cast he
    · push_cast
      rw [abs_le] at hz hw' ⊢
      constructor <;> linarith
  have he : (#S:ℝ) ≤ ∑ k ∈ Icc (-3) (3:ℤ), (#(cell k):ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right he hu.le
    _ ≤ ∑ _k ∈ Icc (-3) (3:ℤ), (2*(2*r)+u₀) := by
      rw [sum_mul]
      refine sum_le_sum fun k _ => packed hu
        (fun b hb d hd' => hd b (mem_filter.mp hb).1 d (mem_filter.mp hd').1)
        (mul_nonneg (by norm_num) hr) (c:=p a + k/2) (fun b hb => (mem_filter.mp hb).2)
    _ ≤ _ := by norm_num [sum_const,Int.card_Icc]; linarith

end Subsum
