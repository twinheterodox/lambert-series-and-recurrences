module

public import PrimeWords.Model

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


def Apart (S T : Finset ℕ) := ∀ i ∈ S, Free T i

/-- An absolute error estimate which composes with other disjoint screens. -/
def Layer (S : Finset ℕ) (w : Weight) (r E : ℝ) :=
  ∀ {T v s F}, Apart S T → Model T v s F → Model (S ∪ T) (w*v) (r*s) (E*F)

theorem Model.nn (h : Model S w r E) : 0 ≤ E := by
  have hf : Free S 1 := fun _ _ => Nat.coprime_one_left _
  exact (abs_nonneg _).trans (h 0 1 0 (by decide) hf)

theorem Layer.one (S : Finset ℕ) : Layer S 1 1 1 := by
  intro T v s F _ h
  simp only [one_mul]
  exact h.mono subset_union_right le_rfl

theorem Layer.zero (S : Finset ℕ) : Layer S 0 0 1 := by
  intro T v s F _ h
  simp only [zero_mul,one_mul]
  exact Model.zero _ h.nn

theorem Layer.mul (h : Layer S w r E) (g : Layer T v s F) (a : Apart S T) :
    Layer (S ∪ T) (w*v) (r*s) (E*F) := by
  intro J u q e H m
  have ht : Apart T J := fun i hi => H i (mem_union_right _ hi)
  have hs : Apart S (T ∪ J) := by
    intro i hi j hj
    exact (mem_union.mp hj).elim (a i hi j) (H i (mem_union_left _ hi) j)
  rw [union_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact h hs (g ht m)

theorem Layer.step {i : ℕ} {k : ℕ}
    (h : Layer S w r (cost B S ^ (k+1))) (g : Layer S v s (cost B S ^ k))
    (hi : i ∉ S) (H : Valid id B (insert i S)) :
    Layer (insert i S) (w - bad B i*v) (r-p id B i*s) (cost B (insert i S)^(k+1)) := by
  intro T u q e a m
  have hs : Apart S T := fun j hj => a j (mem_insert_of_mem hj)
  have hc : Free (S ∪ T) i := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact H.cop i (mem_insert_self ..) j (mem_insert_of_mem h) (by rintro rfl; contradiction)
    exact a i (mem_insert_self ..) j h
  rw [insert_union,sub_mul,sub_mul,mul_assoc,mul_assoc]
  have core := (g hs m).mask hc (H.res i (mem_insert_self ..)) (H.pos i (mem_insert_self ..))
  refine (((h hs m).mono (subset_insert i _) le_rfl).sub core).mono (by rfl) ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (cost_step hi B k) m.nn

def clean (B : ℕ → Finset ℕ) (S : Finset ℕ) : Weight :=
  fun t => if ∀ i ∈ S, t % i ∉ B i then 1 else 0

theorem clean_insert (B : ℕ → Finset ℕ) (i : ℕ) (S : Finset ℕ) :
    clean B (insert i S) = clean B S - bad B i * clean B S := by
  funext t
  by_cases h : t%i ∈ B i <;> simp [clean,bad,h]

theorem clean_bounds (B : ℕ → Finset ℕ) (S : Finset ℕ) (t : ℕ) :
    0 ≤ clean B S t ∧ clean B S t ≤ 1 := by
  unfold clean
  split <;> simp

def Side (up : Bool) (a b : ℝ) := if up then a ≤ b else b ≤ a

theorem block (H : Valid id B S) (k : ℕ) (up : Bool) :
    ∃ w r, Layer S w r (cost B S ^ k) ∧ |r-V id B S| ≤ U id B S * (1/2)^k ∧
      ∀ t, Side up (clean B S t) (w t) := by
  induction S using Finset.induction_on generalizing k up with
  | empty =>
    refine ⟨1,1,by rw [show cost B ∅ ^ k = 1 by simp [cost]]; exact Layer.one _,by simp [V,U],?_⟩
    simp [clean,Side]
  | @insert i S hi ih =>
    cases k with
    | zero =>
      rw [pow_zero,pow_zero,mul_one]
      obtain ⟨hv,h',hu⟩ := H.bounds
      cases up
      · exact ⟨0,0,Layer.zero _,by rw [zero_sub,abs_neg,abs_of_pos hv]; exact h'.trans hu,
          fun t => (clean_bounds B _ t).1⟩
      exact ⟨1,1,Layer.one _,by rw [abs_of_nonneg (sub_nonneg.mpr h')]; linarith,
        fun t => (clean_bounds B _ t).2⟩
    | succ k =>
      have hs := H.mono (subset_insert i S)
      obtain ⟨w,r,h,h₁,h₂⟩ := ih hs (k+1) up
      obtain ⟨v,s,g,g₁,g₂⟩ := ih hs k (!up)
      refine ⟨_,_,h.step g hi H,?_,?_⟩
      · rw [V,prod_insert hi,U,prod_insert hi]
        change |r - p id B i*s - (1 - p id B i)*V id B S| ≤
          (1 + 2*p id B i)*U id B S*(1/2)^(k+1)
        rw [show r - p id B i*s - (1-p id B i)*V id B S =
          (r - V id B S) - p id B i*(s - V id B S) by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_of_nonneg (p_nn _ _ _)]
        refine (add_le_add h₁ (mul_le_mul_of_nonneg_left g₁ (p_nn _ _ _))).trans ?_
        rw [pow_succ]; exact le_of_eq (by ring)
      intro t
      specialize h₂ t
      specialize g₂ t
      rw [clean_insert]
      cases up <;> by_cases h : t%i ∈ B i <;> simp [Side,bad,h] at * <;> linarith


end Screen

end PrimeWords
