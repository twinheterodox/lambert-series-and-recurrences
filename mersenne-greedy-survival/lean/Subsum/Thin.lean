module
public import Subsum.Buckets
public import Subsum.Fresh

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
def Thin (P : ℕ → Prop) (A : ℝ) := Mass (fun v => flag (P v)) A

variable {P Q : ℕ → Prop} {A B : ℝ} {D G m L k b r : ℕ}

theorem thin_of_card [DecidablePred P] (ha : 0 ≤ A) (hp : ∀ V : ℕ, (#((Icc 1 V).filter P):ℝ) ≤ A*V) :
    Thin P A := ⟨fun v => flag_nn _,ha,fun V => by rw [sum_flag]; convert hp V using 3; congr 1⟩

theorem Thin.card (h : Thin P A) (V : ℕ) : (#((Icc 1 V).filter P):ℝ) ≤ A*V := by
  rw [← sum_flag]; exact h.sum V

theorem Thin.weaken (h : Thin P A) (hp : ∀ v, Q v → P v) (hb : A ≤ B) : Thin Q B :=
  h.mono (fun v => flag_nn _) (fun v => by
    by_cases hq : Q v
    · simp [flag,hq,hp v hq]
    · simpa [flag,hq] using flag_nn (P v)) hb

theorem Thin.either (h : Thin P A) (k : Thin Q B) : Thin (fun v => P v ∨ Q v) (A+B) := by
  refine ⟨fun _ => flag_nn _,add_nonneg h.pos k.pos,fun V => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.sum V) (k.sum V))
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  unfold flag
  split_ifs <;> first | norm_num1; done | tauto

theorem thin_union {α : Type*} {S : Finset α} {f : α → ℕ → Prop} {w : α → ℝ}
    (h : ∀ i ∈ S, Thin (f i) (w i)) :
    Thin (fun v => ∃ i ∈ S, f i v) (∑ i ∈ S, w i) := by
  refine ⟨fun _ => flag_nn _,sum_nonneg (fun i hi => (h i hi).pos),fun V => ?_⟩
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun i hi => (h i hi).sum V)
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  by_cases hh : ∃ i ∈ S, f i v
  · rw [flag,ite_eq_left hh]
    obtain ⟨i,hi,hf⟩ := hh
    simpa only [flag,ite_eq_left hf] using
      (single_le_sum (f:=fun i => flag (f i v)) (fun i _ => flag_nn _) hi)
  · rw [flag,ite_eq_right hh]
    exact sum_nonneg fun _ _ => flag_nn _

theorem thin_const {α : Type*} {S : Finset α} {f : α → ℕ → Prop}
    (h : ∀ i ∈ S, Thin (f i) A) :
    Thin (fun v => ∃ i ∈ S, f i v) ((#S:ℝ)*A) := by
  simpa only [sum_const,nsmul_eq_mul] using thin_union (w:=fun _ => A) h

theorem cast_div_upper (a : ℕ) (hd : 0 < D) : (↑(a/D):ℝ) ≤ a/(D:ℝ) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast Nat.mul_div_le a D

theorem remainder (hd : 0 < D) (hk : 0 < k) (r b : ℕ) :
    Thin (fun v => r ≤ v ∧ D ≤ k*v+r ∧ (k*v+r)%D ≤ b)
      (((k:ℝ)+1)/D*(b+1)) := by
  refine thin_of_card (by positivity) fun V => ?_
  let n := (k+1)*V
  let U := Icc 1 (n/D) ×ˢ range (b+1)
  let P : ℕ → Prop := fun v => r ≤ v ∧ D ≤ k*v+r ∧ (k*v+r)%D ≤ b
  have h : #((Icc 1 V).filter P) ≤ #U := by
    refine card_le_card_of_injOn (fun v => ((k*v+r)/D,(k*v+r)%D)) ?_ ?_
    · intro v hv
      obtain ⟨hv,hr,hp,ht⟩ := mem_filter.mp hv
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using hp),
        Nat.div_le_div_right ?_⟩,mem_range.mpr (Nat.lt_succ_of_le ht)⟩
      unfold n
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (mem_Icc.mp hv).2)
        (hr.trans (mem_Icc.mp hv).2)
    · intro v _ w _ he
      obtain ⟨hx,hy⟩ := Prod.mk.inj he
      have hh := Nat.mod_add_div (k*v+r) D
      rw [hx,hy,Nat.mod_add_div] at hh
      exact mul_left_cancel₀ hk.ne' (by omega : k*v = k*w)
  simp only [U,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] at h
  refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (cast_div_upper n hd) (by positivity : 0 ≤ (b:ℝ)+1)).trans_eq ?_
  simp only [n,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  ring

end Subsum
