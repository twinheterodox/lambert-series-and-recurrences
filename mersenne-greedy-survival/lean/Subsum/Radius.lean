module
public import Subsum.Detector

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

def flag (P : Prop) : ℝ := if P then 1 else 0
theorem flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def cost (m v s : ℕ) (g : ℕ → ℕ → ℝ) :=
  ∑ j ∈ range (s+1), (∑ i ∈ kids m v j, g i (s-j)) * u (j+1)

def radius (m X L v s : ℕ) (f : ℕ → ℝ) :=
  (X+2:ℝ) * u s + cost m v s (fun i r => flag (Bad m X L i r f))

variable {m v X L s : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

theorem spread (ha : Lower m X L v s f A) (hb : Lower m X L v s f B) :
    |extra A m v s - extra B m v s| ≤
      cost m v s (fun i r => flag (Bad m X L i r f)) := by
  rw [extra,extra,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  rw [← sub_mul,abs_mul,abs_of_pos (up _),← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i hi => ?_)) (up _).le
  have h₁ := ha.down (Nat.le_of_lt_succ (mem_range.mp hj)) hi
  have h₂ := hb.down (Nat.le_of_lt_succ (mem_range.mp hj)) hi
  by_cases h : i ∈ A <;> by_cases k : i ∈ B
  · simpa [pulse,h,k] using flag_nn (Bad m X L i (s-j) f)
  · have he : Bad m X L i (s-j) f := .inr ⟨B,A,h₂,h₁,k,h⟩
    simp [pulse,h,k,flag,he]
  · have he : Bad m X L i (s-j) f := .inr ⟨A,B,h₁,h₂,h,k⟩
    simp [pulse,h,k,flag,he]
  · simpa [pulse,h,k] using flag_nn (Bad m X L i (s-j) f)

theorem localize (ha : Fit m X L v s f A) (hb : Lower m X L v s g B)
    (he : ∀ i < v, Reach m v s i → f i = g i) (hs : s < v) (hl : s ≤ L) :
    ∃ z : ℤ, |f v - extra B m v s - z - mainPart A v s| ≤ radius m X L v s g := by
  obtain ⟨r,hr⟩ := truncated ha.high ha.size hs
  obtain ⟨z,hz⟩ := ha.top
  have ht := spread (ha.toLower.transport he) hb
  refine ⟨z+r,?_⟩
  push_cast
  rw [abs_le] at hr hz ht ⊢
  have hc := mul_le_mul_of_nonneg_left (anti (Nat.le_succ s)) (Nat.cast_nonneg (α:=ℝ) X)
  unfold radius
  constructor <;> linarith [anti hl]

theorem crossing {x a b R : ℝ} {z w : ℤ} (hz : |x - z - a| ≤ R)
    (hw : |x - w - b| ≤ R) (ha : 0 ≤ a ∧ a ≤ 1/2) (hb : 1/2 ≤ b ∧ b ≤ 1) :
    ∃ k : ℤ, |2*x - k| ≤ 2*R := by
  rw [abs_le] at hz hw
  by_cases h : z ≤ w
  · have ht : (z:ℝ) ≤ w := by exact_mod_cast h
    refine ⟨2*z+1,?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · have ht : (w:ℝ)+1 ≤ z := by exact_mod_cast (show w+1 ≤ z by omega)
    refine ⟨2*z,?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith

theorem centered (g : ℕ → ℝ) (m X : ℕ) (hs : s < v) (hl : s ≤ L) :
    ∃ c : ℝ, ∀ f : ℕ → ℝ, (∀ i < v, Reach m v s i → f i = g i) →
      Bad m X L v s f → ∃ k : ℤ, |2*(f v - c) - k| ≤ 2*radius m X L v s g := by
  by_cases h : ∃ B, Lower m X L v s g B
  · obtain ⟨B,hb⟩ := h
    refine ⟨extra B m v s,fun f he h => ?_⟩
    rcases h with ⟨A,ha,ht⟩|⟨A,C,ha,hc,ht,hu⟩
    · obtain ⟨z,hz⟩ := localize ha hb he hs hl
      rw [main_zero ht,sub_zero,abs_le] at hz
      refine ⟨2*z,?_⟩
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨z,hz⟩ := localize ha hb he hs hl
      obtain ⟨w,hw⟩ := localize hc hb he hs hl
      apply crossing hz hw
      · simpa [pulse,ht] using main_bounds A v s
      · have hm := main_bounds C v s
        rw [pulse,ite_eq_left hu] at hm
        constructor <;> linarith
  · refine ⟨0,fun f he hh => (h ?_).elim⟩
    rcases hh with ⟨A,ha,_⟩|⟨A,B,ha,_⟩ <;> exact ⟨A,ha.toLower.transport he⟩

end Subsum
