module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LambertAlgebraic
open Polynomial

/-- Integral specializations at every integer base suffice to remove a
possible pole at the origin. -/
theorem remove_origin {A : ℤ[X]} {m : ℕ}
    (h : ∀ b : ℕ, 2 ≤ b → (b:ℤ)^m ∣ A.eval (b:ℤ)) : X^m ∣ A := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    have hz : A.coeff 0 = 0 := by
      let b := (A.coeff 0).natAbs+2
      obtain ⟨Q,hQ⟩ := (X_dvd_sub_C : X ∣ A - C (A.coeff 0))
      have hb : (b:ℤ) ∣ A.eval b := (dvd_pow_self _ (Nat.succ_ne_zero m)).trans (h b (by omega))
      have he := congrArg (fun P : ℤ[X] ↦ P.eval (b:ℤ)) hQ
      simp only [eval_sub, eval_C, eval_mul, eval_X] at he
      have hc : (b:ℤ) ∣ A.coeff 0 := by
        rw [show A.coeff 0 = A.eval (b:ℤ) - (b:ℤ)*Q.eval (b:ℤ) by omega]
        exact dvd_sub hb (dvd_mul_right ..)
      by_contra hn
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hc)
      simp only [Int.natAbs_natCast] at this
      omega
    obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr hz
    rw [pow_succ']
    refine mul_dvd_mul_left X (ih (fun b hb ↦ ?_))
    have ht := h b hb
    rw [eval_mul,eval_X,pow_succ'] at ht
    obtain ⟨c,hc⟩ := ht
    rw [mul_assoc] at hc
    exact ⟨c,mul_left_cancel₀ (by omega : (b:ℤ) ≠ 0) hc⟩

end LambertAlgebraic
