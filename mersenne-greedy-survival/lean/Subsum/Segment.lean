module
public import Subsum.Route

@[expose] public section

noncomputable section
namespace Subsum
open Finset

structure Segment (m Y Z v s t p q d i e r : ℕ) (l b : List ℕ) : Prop where
  smooth : Smooth Y p
  pos : 0 < q
  high : m < i
  prod : l.prod = p*q*d*b.prod
  medium : mid Y Z l = q * mid Y Z b
  loc : i*d = v/(p*q)+e
  delay : e+r ≤ s
  rest : Route m i r t b
  kind : (d = 1 ∧ b = [] ∧ i = t) ∨ (Z < d ∧ b.length < l.length)

variable {m Y Z v s t p q d i e r : ℕ} {l b : List ℕ}

theorem segment (h : Route m v s t l) (hv : m < v)  :
    ∃ p q d i e r b, Segment m Y Z v s t p q d i e r l b := by
  induction h with
  | root v s => exact ⟨1,1,1,v,0,s,[],.one,Nat.one_pos,hv,by simp,by simp,
      by simp,by simp,.root ..,.inl ⟨rfl,rfl,rfl⟩⟩
  | @via v w j s t a l hj hw _ ha he hl ih =>
    by_cases hZ : Z < a
    · exact ⟨1,1,a,w,j,s-j,l,.one,Nat.one_pos,hw,by simp,
        by rw [mid_step]; simp [not_le.mpr hZ],by simpa using he,
        by omega,hl,.inr ⟨hZ,by simp⟩⟩
    obtain ⟨p,q,d,i,e,r,b,H⟩ := ih hw
    have he' : w/(p*q) = (v+j)/(a*(p*q)) := by
      rw [← Nat.div_div_eq_div_mul _ a (p*q),← he,Nat.mul_div_cancel _ (by omega : 0 < a)]
    have hh := shift_div v j (a*(p*q)) (Nat.mul_pos (by omega) (Nat.mul_pos H.smooth.pos H.pos))
    let e' := (v+j)/(a*(p*q)) - v/(a*(p*q)) + e
    have hd : e'+r ≤ s := by unfold e'; have := H.delay; omega
    have hf : i*d = v/(a*(p*q))+e' := by rw [H.loc,he']; unfold e'; omega
    have ht : (d = 1 ∧ b = [] ∧ i = t) ∨ (Z < d ∧ b.length < (a::l).length) :=
      H.kind.imp_right fun h => ⟨h.1,h.2.trans (by simp)⟩
    by_cases hA : a ≤ Y
    · refine ⟨a*p,q,d,i,e',r,b,.step ha hA H.smooth,H.pos,H.high,?_,?_,?_,hd,H.rest,ht⟩
      · rw [List.prod_cons,H.prod]; ring
      · rw [mid_step,H.medium]; simp [not_lt.mpr hA]
      · rw [mul_assoc]; exact hf
    · refine ⟨p,a*q,d,i,e',r,b,H.smooth,Nat.mul_pos (by omega) H.pos,H.high,?_,?_,?_,
        hd,H.rest,ht⟩
      · rw [List.prod_cons,H.prod]; ring
      · rw [mid_step,H.medium,ite_eq_left ⟨by omega,by omega⟩,mul_assoc]
      · rw [mul_left_comm p a q]; exact hf

theorem Segment.dpos (h : Segment m Y Z v s t p q d i e r l b) : 0 < d :=
  h.kind.elim (fun h => h.1 ▸ Nat.one_pos) fun h => Nat.zero_lt_of_lt h.1

theorem Segment.bound (h : Segment m Y Z v s t p q d i e r l b) (hs : 2*s ≤ m) :
    p*q*d*i ≤ 2*v := by
  have hh : 2*e ≤ i*d := le_trans (by have := h.high; have := h.delay; omega : 2*e ≤ i)
    (Nat.le_mul_of_pos_right i h.dpos)
  have he : d*i ≤ 2*(v/(p*q)) := by rw [mul_comm]; have := h.loc; omega
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

end Subsum
