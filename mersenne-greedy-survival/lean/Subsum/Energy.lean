module
public import Subsum.Wave

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped ComplexConjugate
variable {S : Finset ℕ} {q : ℕ}

def separate (S : Finset ℕ) (q : ℕ) := ∀ a ∈ S, ∀ b ∈ S, b ≡ a [MOD q] → b = a
def amp (S : Finset ℕ) (z : ℝ) := ∑ a ∈ S, wave (a*z)

theorem energy (hq : 0 < q) (hs : separate S q) (x : ℝ) :
    ∑ j ∈ range q, ‖amp S (j/q-x)‖^2 = (#S:ℝ) * q := by
  apply Complex.ofReal_injective
  push_cast
  have hex (z : ℝ) :
      (‖amp S z‖:ℂ)^2 = ∑ a ∈ S, ∑ b ∈ S, wave ((a-b:ℝ)*z) := by
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [amp,map_sum,sum_mul,mul_sum,sub_mul,wave_sub]
    rw [sum_comm]
  simp_rw [hex]
  rw [sum_comm]
  trans ∑ _a ∈ S, (q:ℂ)
  · refine sum_congr rfl fun a ha => ?_
    rw [sum_comm,sum_eq_single_of_mem a ha]
    · simp [wave]
    · exact fun b hb hne => wave_vanish hq (fun h => hne (hs a ha b hb h)) x
  · simp

def plus (S : Finset ℕ) (v : ℕ) := S.image (·+v)
def edge (S : Finset ℕ) (v : ℕ) := S.filter fun a => a+v ∉ S

theorem edge_size (S : Finset ℕ) (v : ℕ) :
    #(plus S v \ S) = #(edge S v) ∧ #(S \ plus S v) = #(edge S v) := by
  have he : plus S v \ S = plus (edge S v) v := by
    ext b
    simp only [plus,edge,mem_sdiff,mem_image,mem_filter]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,h⟩
      exact ⟨a,⟨ha,h⟩,rfl⟩
    · rintro ⟨a,⟨ha,h⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,h⟩
  have hc (A) : #(plus A v) = #A := card_image_of_injective _ (add_left_injective v)
  rw [he,hc]
  constructor
  · rfl
  have h₁ := card_sdiff_add_card_inter (plus S v) S
  have h₂ := card_sdiff_add_card_inter S (plus S v)
  rw [he,hc,hc,inter_comm] at h₁
  omega

theorem energy_diff (hq : 0 < q) (hs : separate S q) (x : ℝ) (v : ℕ) :
    ∑ j ∈ range q, ‖wave (v*(j/q-x))-1‖^2 * ‖amp S (j/q-x)‖^2 ≤
      4 * #(edge S v) * (q:ℝ) := by
  have he (z : ℝ) : (wave (v*z)-1) * amp S z =
      amp (plus S v \ S) z - amp (S \ plus S v) z := by
    have hm : wave (v*z)*amp S z = amp (plus S v) z := by
      unfold amp plus
      rw [sum_image (add_left_injective v).injOn,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Nat.cast_add,add_mul,wave_add,mul_comm]
    rw [sub_mul,one_mul,hm]
    have hu (A B : Finset ℕ) : amp (A \ B) z + amp (A ∩ B) z = amp A z :=
      by
        unfold amp
        rw [← sum_union (disjoint_sdiff_inter A B),sdiff_union_inter]
    have h₁ := hu (plus S v) S
    rw [inter_comm] at h₁
    linear_combination hu S (plus S v) - h₁
  have hp : separate (plus S v) q := by
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    rw [hs i hi k hk (Nat.ModEq.add_right_cancel' v h)]
  have hd (A B : Finset ℕ) (h : separate A q) : separate (A \ B) q :=
    fun a ha b hb => h a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  let f (A : Finset ℕ) (j : ℕ) := ‖amp A (j/q-x)‖^2
  trans ∑ j ∈ range q, (2*f (plus S v \ S) j + 2*f (S \ plus S v) j)
  · refine sum_le_sum fun j _ => ?_
    unfold f
    rw [← mul_pow,← norm_mul,he]
    generalize amp (plus S v \ S) _ = a
    generalize amp (S \ plus S v) _ = b
    nlinarith [sq_le_sq' ((neg_nonpos.mpr (add_nonneg (norm_nonneg a) (norm_nonneg b))).trans
      (norm_nonneg (a-b))) (norm_sub_le a b),sq_nonneg (‖a‖-‖b‖)]
  unfold f
  rw [sum_add_distrib,← mul_sum,← mul_sum,energy hq (hd _ _ hp),energy hq (hd _ _ hs),
    (edge_size S v).1,(edge_size S v).2]
  exact le_of_eq (by ring)

end Subsum
