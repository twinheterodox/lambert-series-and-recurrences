module
public import Subsum.LongRuns

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {q a m X D : ℕ} {x y : ℝ} {A : Finset ℕ}

def frac (q a : ℕ) := (a:ℝ)/q

def pool (q : ℕ) := (Icc 0 ⌊E*q⌋₊).filter (fun a => a.Coprime q)

def passes (q X : ℕ) := (pool q).filter (fun a => Pass (frac q a) X)

def allCount (q : ℕ) : ℝ := #(pool q)
def passCount (q X : ℕ) : ℝ := #(passes q X)

def slice (q X m : ℕ) (A : Finset ℕ) :=
  (passes q X).filter (fun a => trace m (frac q a) = A)

def sectionGrid (q : ℕ) (x y : ℝ) := reduced q (x*q) (y*q)

theorem E_ge : 1 ≤ E := by simpa [u,E] using tail_ge 0

theorem E_pos : 0 < E := lt_of_lt_of_le zero_lt_one E_ge

theorem grid_mem (hq : 0 < q) (hx : 0 ≤ x) :
    a ∈ sectionGrid q x y ↔ x < frac q a ∧ frac q a ≤ y ∧ a.Coprime q := by
  have hp : 0 < (q:ℝ) := by positivity
  rw [sectionGrid,reduced_mem hq (by positivity),frac,lt_div_iff₀ hp,div_le_iff₀ hp]

theorem pool_mem (hq : 0 < q) :
    a ∈ pool q ↔ frac q a ≤ E ∧ a.Coprime q := by
  have hp := E_pos
  rw [pool,mem_filter,mem_Icc,Nat.le_floor_iff (by positivity),frac,div_le_iff₀ (by positivity)]
  exact and_congr_left' (and_iff_right (Nat.zero_le a))

theorem pool_eq (hq : 2 ≤ q) : pool q = sectionGrid q 0 E := by
  ext a
  rw [pool_mem (by omega),grid_mem (by omega) le_rfl]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have ha : 0 < a := by
    by_contra! hz
    have he := h.2
    simp [show a = 0 by omega] at he
    omega
  unfold frac
  positivity

theorem grid_count (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    |(#(sectionGrid q x y):ℝ) - (y-x)*q.totient| ≤ 2^(D/2) := by
  rw [ratio_totient,← mul_assoc,sub_mul]
  exact reduced_bound hq hd hD (by positivity) (mul_le_mul_of_nonneg_right hy (by positivity))

theorem pass_sum (q X m : ℕ) : passCount q X = ∑ A ∈ words m, (#(slice q X m A):ℝ) := by
  unfold passCount slice
  rw [← Nat.cast_sum]
  exact congrArg _ (card_eq_sum_card_fiberwise (fun a _ => trace_mem m (frac q a)))

theorem slice_upper (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D)
    (hm : m ≤ X) (ha : A ∈ words m) :
    (#(slice q X m A):ℝ) ≤ T m*q.totient + 2^(D/2) + 1 := by
  let U := sectionGrid q (amount A) (amount A+T m)
  have he : slice q X m A ⊆ insert ⌊amount A*q⌋₊ U := by
    intro a hh
    obtain ⟨h,hh⟩ := mem_filter.mp hh
    obtain ⟨h,hp⟩ := mem_filter.mp h
    have ht := prefix_outside hm hp
    rw [hh] at ht
    rcases ht.1.eq_or_lt with heq|hl
    · have hd : amount A*q = (a:ℝ) := by rw [heq,frac,div_mul_cancel₀ _ (by positivity)]
      exact mem_insert.mpr (Or.inl (by rw [hd,Nat.floor_natCast]))
    · exact mem_insert_of_mem ((grid_mem hq (amount_nn ha)).mpr
        ⟨hl,ht.2,((pool_mem hq).mp h).2⟩)
  have hi : # (slice q X m A) ≤ #U+1 := (card_le_card he).trans (card_insert_le ..)
  have hb := abs_le.mp (grid_count hq hd hD (amount_nn ha)
    (le_add_of_nonneg_right ((up m).le.trans (tail_ge _))))
  rw [add_sub_cancel_left] at hb
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add (by unfold U; linarith) le_rfl

end Subsum
