module
public import Subsum.Positive

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {v j s m n X : ℕ} {A : Finset ℕ}

def kids (m v j : ℕ) := (Ioo m v).filter (· ∣ v+j)

theorem child {i : ℕ} (h : i ∈ kids m v j) :
    m < i ∧ i < v ∧ ∃ d : ℕ, 2 ≤ d ∧ i*d = v+j := by
  obtain ⟨hi,d,hd⟩ := mem_filter.mp h
  obtain ⟨h₀,h₁⟩ := mem_Ioo.mp hi
  refine ⟨h₀,h₁,d,?_,hd.symm⟩
  by_contra! hu
  interval_cases d <;> simp at hd <;> omega

def pulse (A : Finset ℕ) (v : ℕ) : ℝ := if v ∈ A then 1 else 0

def mainPart (A : Finset ℕ) (v s : ℕ) :=
  ∑ j ∈ range (s+1), pulse A (v+j) * u (j+1)

def extra (A : Finset ℕ) (m v s : ℕ) :=
  ∑ j ∈ range (s+1), (∑ i ∈ kids m v j, pulse A i) * u (j+1)

theorem splitHits (ha : ∀ d ∈ A, m < d) (hj : j < v) :
    (#(hits A (v+j)):ℝ) = pulse A (v+j) + ∑ i ∈ kids m v j, pulse A i := by
  have he : hits A (v+j) = (insert (v+j) (kids m v j)).filter (· ∈ A) := by
    ext i
    simp only [hits,kids,mem_filter,mem_Ioo,mem_insert]
    constructor
    · rintro ⟨hi,hd⟩
      refine ⟨or_iff_not_imp_left.mpr fun hn => ⟨⟨ha i hi,?_⟩,hd⟩,hi⟩
      obtain ⟨d,hd⟩ := hd
      rcases d with _|_|d
      · simp at hd; omega
      · simp at hd; omega
      · rw [Nat.mul_succ,Nat.mul_succ] at hd; omega
    · rintro ⟨rfl|⟨_,hd⟩,hi⟩
      · exact ⟨hi,dvd_refl _⟩
      · exact ⟨hi,hd⟩
  have ho : v+j ∉ kids m v j := fun h => by
    have := (mem_Ioo.mp (mem_filter.mp h).1).2
    omega
  rw [he,filter_insert]
  simp only [pulse,← sum_filter]
  split
  · rw [card_insert_of_notMem (fun h => ho (mem_filter.mp h).1)]
    simp [add_comm]
  · simp

theorem main_bounds (A : Finset ℕ) (v s : ℕ) :
    pulse A v / 2 ≤ mainPart A v s ∧ mainPart A v s ≤ pulse A v / 2 + 1/2 := by
  rw [mainPart,sum_range_succ',Nat.add_zero,show u (0+1)=1/2 by norm_num [u]]
  have h : ∑ j ∈ range s, pulse A (v+(j+1)) * u (j+1+1) ≤ u 1 := by
    refine le_trans ?_ ((usum 1).summable.sum_le_tsum (range s) (fun _ _ => (up _).le)
      |>.trans_eq (usum 1).tsum_eq)
    apply sum_le_sum
    intro j _
    rw [show j+1+1=1+1+j by omega]
    exact mul_le_of_le_one_left (up _).le (by unfold pulse; split <;> norm_num)
  have hlo : 0 ≤ ∑ j ∈ range s, pulse A (v+(j+1)) * u (j+1+1) :=
    sum_nonneg fun j _ => mul_nonneg (by unfold pulse; split <;> norm_num) (up _).le
  norm_num [u] at h hlo ⊢
  constructor <;> linarith

theorem main_zero (ha : ∀ d ∈ A, d < v) (s : ℕ) : mainPart A v s = 0 := by
  apply sum_eq_zero
  intro j _
  have h : v+j ∉ A := fun h => by have := ha _ h; omega
  simp [pulse,h]

end Subsum
