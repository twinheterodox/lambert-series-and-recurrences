module
public import Subsum.Positive

@[expose] public section

noncomputable section
namespace Subsum
open Finset

/-- A scaled bound for every word whose digits stop by y. -/
def Cost (y J c : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ d ∈ A, 32 < d ∧ d ≤ y) →
  ∀ R, HasSum (Stream A y) R → (2:ℝ)^J * R ≤ c

def Cap (v b : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ d ∈ A, 32 < d ∧ d < v) → #(hits A v) ≤ b

variable {y J b c s : ℕ}

theorem stepCost (h : Cap (y+1) b) (ht : Cost (y+1) J c) :
    Cost y (J+1) (2^J*b+c) := by
  intro A ha R hr
  have hs : HasSum (Stream A (y+1)) (2 * (R - Stream A y 0)) := by
    have hu := ((hasSum_nat_add_iff' 1).mpr hr).mul_left 2
    rw [sum_range_one] at hu
    refine hu.congr_fun fun j => ?_
    simp only [Stream, show y+(j+1+1)=y+1+(j+1) by omega]
    rw [← mul_assoc, mul_comm (2:ℝ),mul_assoc,← ustep]
  have ht' := ht A (fun d hd => ⟨(ha d hd).1,(ha d hd).2.trans (Nat.le_succ _)⟩) _ hs
  have h' : (#(hits A (y+1)):ℝ) ≤ b := by exact_mod_cast h A (fun d hd => ⟨(ha d hd).1,Nat.lt_succ_of_le (ha d hd).2⟩)
  simp only [Stream,zero_add,u,pow_one] at ht'
  push_cast
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 2^J)]

theorem guardCost (h : Cost y J c) (small : c < 2^J) : Guard y := by
  intro A ha R hr
  have hu : (c:ℝ) < 2^J := by exact_mod_cast small
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact (h A ha R hr).trans_lt hu) (by positivity)

/-- Every divisor or its partner is small. -/
theorem pairs (A : Finset ℕ) {v t : ℕ} (hv : 0 < v) (hb : v < (t+1)^2) :
    #(hits A v) ≤ 2*t := by
  let S := Icc 1 t
  have hs : hits A v ⊆ S ∪ S.image (v / ·) := by
    intro d hd
    have hdv := (mem_filter.mp hd).2
    have hp := Nat.pos_of_dvd_of_pos hdv hv
    by_cases hh : d ≤ t
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp,hh⟩)
    have he := Nat.div_mul_cancel hdv
    have hl : 0 < v / d := Nat.div_pos (Nat.le_of_dvd hv hdv) hp
    have hu : v / d ≤ t := by
      by_contra! hf
      have := Nat.mul_le_mul (show t+1 ≤ v / d from hf) (show t+1 ≤ d by omega)
      rw [he,← sq] at this
      omega
    exact mem_union_right _ (mem_image.mpr
      ⟨v/d,mem_Icc.mpr ⟨hl,hu⟩,Nat.div_div_self hdv hv.ne'⟩)
  have hS : #S = t := by simp [S]
  exact (card_le_card hs).trans ((card_union_le ..).trans (by
    rw [two_mul,← hS]; exact Nat.add_le_add_left card_image_le _))

theorem tailCost (h : y < (s+1)^2) : Cost y 0 (2*(s+3)) := by
  intro A _ R hr
  have h₁ : HasSum (fun j : ℕ => (j:ℝ)*u (j+1)) 1 := by
    have hh := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_right (1/2)
    norm_num at hh
    refine hh.congr_fun fun j => ?_
    simp [u,pow_succ]
    ring
  have h₂ := (((usum 0).mul_left ((s:ℝ)+2)).add h₁).mul_left 2
  have he : (2:ℝ) * (((s:ℝ)+2)*u 0 + 1) = ↑(2*(s+3) : ℕ) := by norm_num [u,add_assoc]
  rw [pow_zero,one_mul,← he]
  refine hasSum_le ?_ hr h₂
  intro j
  have hc : (#(hits A (y+(j+1))):ℝ) ≤ 2*((s:ℝ)+2+j) := by
    exact_mod_cast pairs A (by omega : 0 < y+(j+1)) (show y+(j+1)<(s+2+j+1)^2 by nlinarith [h,Nat.zero_le (s*j)])
  simp only [Stream,zero_add,add_comm 1 j]
  linarith [mul_le_mul_of_nonneg_right hc (up (j+1)).le]

end Subsum
