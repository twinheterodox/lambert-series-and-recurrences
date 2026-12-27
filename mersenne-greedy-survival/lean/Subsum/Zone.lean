module
public import Subsum.Joint

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical symmDiff
variable {A B : Finset ℕ} {D m L N J n H h : ℕ} {x c : ℝ}

def zone (D m : ℕ) (c : ℝ) := (words D).filter (fun A => |piece A 1 m - c| ≤ 4*u m)

theorem piece_in (A : Finset ℕ) (hm : m ≤ D) :
    piece A 1 m ≤ piece A 1 D ∧ piece A 1 D ≤ piece A 1 m + u m := by
  have he := piece_add A 1 m (D-m)
  rw [Nat.add_sub_of_le hm] at he
  rw [he]
  have hb := piece_bounds A (1+m) (D-m)
  constructor <;> nlinarith [up m,up (D-m)]

theorem zone_mem (ha : A ∈ words D) (hm : m ≤ D) (hx : |piece A 1 D - c| ≤ 3*u m) :
    A ∈ zone D m c := by
  have hh := piece_in A hm
  rw [abs_le] at hx
  exact mem_filter.mpr ⟨ha,abs_le.mpr (by constructor <;> linarith)⟩

theorem zone_free (D m : ℕ) (c : ℝ) : Free (zone D m c) (Ioc m D) := by
  intro A ha b hb
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨words_mem.mpr ?_,?_⟩
  · intro i hi
    rcases mem_symmDiff.mp hi with he|he
    · exact words_mem.mp ha he.1
    · exact mem_Icc.mpr (by have := mem_Ioc.mp (hb he.1); omega)
  have he : piece (A ∆ b) 1 m = piece A 1 m := by
    refine piece_eq fun i hi => ?_
    have ht : i ∉ b := fun hg => by
      have := mem_Ioc.mp (hb hg)
      have := mem_Ico.mp hi
      omega
    simp [mem_symmDiff,ht]
  rwa [he]

theorem word_close (ha : A ∈ words D) (hb : B ∈ words D)
    (he : |piece A 1 D-piece B 1 D| < u D) : A = B := by
  ext t
  by_cases ht : t ∈ Icc 1 D
  · exact piece_close he t (by simp only [mem_Icc,mem_Ico] at *; omega)
  · simp [show t ∉ A from fun h => ht (words_mem.mp ha h),
      show t ∉ B from fun h => ht (words_mem.mp hb h)]

theorem zone_card (hm : m ≤ D) (c : ℝ) :
    (#(zone D m c):ℝ) * u D ≤ 11 * u m := by
  refine (packed (p:=fun A => piece A 1 D) (c:=c) (r:=5*u m) (up D)
    (fun _ ha _ hb hn => le_of_not_gt fun h =>
      hn (word_close (mem_filter.mp ha).1 (mem_filter.mp hb).1 h))
    (mul_nonneg (by norm_num) (up _).le) ?_).trans (by linarith [anti hm])
  intro A ha
  have h := abs_le.mp (mem_filter.mp ha).2
  have hb := piece_in A hm
  exact abs_le.mpr (by constructor <;> linarith)

def projects (S : Finset ℕ) (m L N : ℕ) (f : ℕ → ℝ) (x : ℝ) :=
  ∀ y ∈ S, ∀ i ∈ sites m L N y, ∃ z : ℤ, |f i - z - 2^(i-1)*x| ≤ u L

theorem marked {S : Finset ℕ} {f : Finset ℕ → ℕ → ℝ} {Ω : Finset (Finset ℕ)}
    {P : Finset ℕ} (ha : A ∈ Ω) (hx : Near x m n P) (hn : 2*n ≤ N)
    (hk : Pack D m L N J n H S) (he : projects S m L N (f A) x) :
    A ∈ suspects Ω f m N L S := by
  have hm := (hx.limits _ hx.last).1
  refine mem_filter.mpr ⟨ha,fun y hy => ?_⟩
  have hu := hk.good y hy
  have hh := hu.high
  exact detect hx (by omega) hu.low hh fun i hi =>
    he y hy i (site_mem (hm.trans hu.low) (by omega) hi)

structure Ready (D m L N J H h : ℕ) : Prop where
  pos : 1 ≤ h
  len : L = 120*h
  size : N ≤ 2^h
  pre : 5*L ≤ m
  fit : m < D
  pack : Enough D m L N J H

theorem Ready.bound {S : Finset ℕ} (hr : Ready D m L N J H h)
    (hn : m < n) (hn' : 2*n ≤ N) (hk : Pack D m L N J n H S)
    (F : ℕ → ℝ) (s : ℕ → Bool) (c : ℝ) :
    (#(suspects (zone D m c) (observe D L F s) m N L S):ℝ) * u D ≤
      11*u m*u (12*h*H) := by
  refine (mul_le_mul_of_nonneg_right (joint hr.pos hr.len hr.size hr.pre hn hn'
    (F:=F) (s:=s) (zone_free D m c) hk) (up D).le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (zone_card hr.fit.le _) (up _).le

end Subsum
