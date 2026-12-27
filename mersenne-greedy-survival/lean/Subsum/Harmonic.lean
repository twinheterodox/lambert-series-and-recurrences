module
public import Subsum.Thin

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {m G L D h N : ℕ} {A B C : ℝ} {F : ℕ → ℝ} {P : ℕ → Prop}

theorem Mass.harmonic (hf : Mass F A) (hn : N ≤ 2^h) :
    ∑ u ∈ Icc 1 N, F u / u ≤ (2*(h:ℝ)+1)*A := by
  suffices ∑ u ∈ Icc 1 (2^h), F u / u ≤ (2*(h:ℝ)+1)*A from
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn)
      (fun u _ _ => div_nonneg (hf.nn u) (by positivity))).trans this
  clear hn
  induction h with
  | zero => simpa using hf.sum 1
  | succ h ih =>
    let n : ℕ := 2^h
    have hp : 0 < n := by unfold n; positivity
    rw [pow_succ]
    have he : Icc 1 (n*2) = Icc 1 n ∪ Ioc n (n*2) := by
      ext; simp only [mem_union,mem_Icc,mem_Ioc]; omega
    rw [he,sum_union (by exact disjoint_left.mpr (fun i hi hi' =>
      (mem_Ioc.mp hi').1.not_ge (mem_Icc.mp hi).2))]
    have ht : ∑ u ∈ Ioc n (n*2), F u / u ≤ 2*A := by
      calc
        _ ≤ ∑ u ∈ Ioc n (n*2), F u / n :=
          sum_le_sum fun i hi => div_le_div_of_nonneg_left (hf.nn _) (by positivity)
            (Nat.cast_le.mpr (mem_Ioc.mp hi).1.le)
        _ ≤ (A * ↑(n*2)) / (n:ℝ) := by
          rw [← sum_div]
          refine div_le_div_of_nonneg_right (le_trans ?_ (hf.sum (n*2))) (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Icc.mpr
            ⟨le_trans hp (mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩) (fun i _ _ => hf.nn _)
        _ = _ := by push_cast; field_simp
    push_cast
    unfold n at *
    linarith

theorem Thin.relax (h : Thin P A) (hb : A ≤ B) : Thin P B :=
  h.weaken (fun _ hp => hp) hb

theorem thin_lift {f : ℕ → ℕ → Prop} (ha : Mass F A) (hb : 0 ≤ B) (hn : N ≤ 2^h)
    (hs : ∀ u ∈ Icc 1 N, Thin (f u) (B*(F u/u))) :
    Thin (fun v => ∃ i ∈ Icc 1 N, f i v) (B*((2*h+1:ℝ)*A)) :=
  (thin_union (w:=fun u => B*(F u/u)) hs).relax
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ha.harmonic hn) hb)

theorem exception_mass (hd : 0 < D) (hm : 2*(G*L+L) ≤ m) :
    Thin (exceptional D G L m) (G*(((G:ℝ)+1)/D * (2*(G*L+L:ℝ)+1))) := by
  let f (k u : ℕ) := m < u ∧ (k*u+(G*L+L))%D ≤ 2*(G*L+L)
  have hb (k) (hk : k ∈ Icc 1 G) :
      Thin (f k) (((G:ℝ)+1)/D * (2*(G*L+L:ℝ)+1)) := by
    have hp := (mem_Icc.mp hk).1
    refine (remainder hd hp (G*L+L) (2*(G*L+L))).weaken ?_ ?_
    · rintro u ⟨hu,h⟩
      have hh := Nat.le_mul_of_pos_left u hp
      refine ⟨by omega,?_,h⟩
      by_contra! hl
      rw [Nat.mod_eq_of_lt hl] at h; omega
    · push_cast
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.add_le_add_right (mem_Icc.mp hk).2 1) (by positivity))
        (by positivity)
  have ht := thin_const (S:=Icc 1 G) hb
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact ht.weaken (fun u ⟨hu,k,hk,he⟩ => ⟨k,hk,hu,he⟩) le_rfl

end Subsum
