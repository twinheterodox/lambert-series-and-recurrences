module
public import Multiplicity.Basic

@[expose] public section
namespace Multiplicity
open Finset LargeBases
noncomputable section
variable {b s n i l a : ℕ} {f : ℕ → ℕ}

def reserve (b n : ℕ) : ℝ := b * w b (n+1) - 1/(b:ℝ)^n

theorem reserve_pos (hb : 2 ≤ b) (n : ℕ) : 0 < reserve b n := by
  have h := mul_lt_mul_of_pos_left (w_gt hb (Nat.succ_pos n))
    (show 0 < (b:ℝ) by positivity)
  rw [pow_succ] at h
  apply sub_pos.mpr
  convert h using 1
  field_simp

theorem reserve_step (hb : 2 ≤ b) (hi : i < b) (n : ℕ) :
    i * (w b (n+1) - 1/(b:ℝ)^(n+1)) + reserve b (n+1) ≤ reserve b n := by
  have h := w_lt hb (Nat.succ_pos n) (Nat.succ_pos 0)
  rw [pow_one,mul_one_div,lt_div_iff₀ (by positivity)] at h
  have hi' : (i:ℝ) ≤ b-1 := by rw [le_sub_iff_add_le]; exact_mod_cast hi
  have h' := mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr (w_gt hb (Nat.succ_pos n)).le)
  have e : (b:ℝ)*(1/(b:ℝ)^(n+1)) = 1/(b:ℝ)^n := by rw [pow_succ]; field_simp
  unfold reserve
  simp only [Nat.succ_eq_add_one,zero_add] at h h'
  linear_combination h + h' - e

theorem block (hb : 2 ≤ b) (hs : 2 ≤ s) (hi : i < b) (ha : a < b^l) :
    ∃ f : ℕ → ℕ, (∀ d, f d < b) ∧ (∀ d < s, f d = 0) ∧ f s = i ∧
      0 ≤ pref b f (s+l) - i*w b s - a/(b:ℝ)^(s+l) ∧
      pref b f (s+l) - i*w b s - a/(b:ℝ)^(s+l) + reserve b (s+l) ≤ reserve b s := by
  induction l generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    let f := fun j : ℕ => if j = s then i else 0
    have he : pref b f s = i*w b s := by
      unfold pref
      rw [sum_eq_single_of_mem s (mem_range.mpr (by omega))]
      · simp [f]
      · intro d _ hd
        simp [f,hd]
    exact ⟨f,fun d => by dsimp [f]; split <;> omega,
      fun d hd => ite_eq_right (ne_of_lt hd),ite_eq_left rfl,by simp [ha0,he],by simp [ha0,he]⟩
  | succ l ih =>
    have hd : a / b < b^l := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])
    obtain ⟨f,hf,h0,he,hlo,hhi⟩ := ih hd
    let g := Function.update f (s+l+1) (a%b)
    have hg (j : ℕ) (hj : j ≤ s+l) : g j = f j := Function.update_of_ne (by omega) _ _
    have hk : g (s+l+1) = a%b := Function.update_self _ _ _
    have hmod := Nat.mod_lt a (show 0 < b by omega)
    have hbound : ∀ d, g d < b := by
      intro d
      by_cases e : d = s+l+1
      · rwa [e,hk]
      · rw [show g d = f d from Function.update_of_ne e _ _]; exact hf d
    have hval : (a:ℝ) = b * (↑(a/b):ℝ) + ↑(a%b) := by exact_mod_cast (Nat.div_add_mod a b).symm
    have eq : pref b g (s+l+1) - i*w b s - a/(b:ℝ)^(s+l+1) =
        (pref b f (s+l) - i*w b s - (↑(a/b):ℝ)/(b:ℝ)^(s+l)) +
        ↑(a%b)*(w b (s+l+1)-1/(b:ℝ)^(s+l+1)) := by
      rw [pref_step,hk,pref_congr hg,hval,pow_succ]
      field_simp
      ring
    rw [← add_assoc]
    refine ⟨g,hbound,fun d hd => (hg d (by omega)).trans (h0 d hd),(hg s (by omega)).trans he,?_,?_⟩
    · rw [eq]
      exact add_nonneg hlo (mul_nonneg (by positivity) (sub_nonneg.mpr (w_gt hb (by omega)).le))
    · rw [eq,add_assoc]
      exact (add_le_add_right (reserve_step hb hmod (s+l)) _).trans hhi

theorem scale_w (hb : 2 ≤ b) (hs : 2 ≤ s) :
    (b:ℝ)^(2*s) * w b s = (b:ℝ)^s + 1 + w b s := by
  have := denom hb (show s ≠ 0 by omega)
  rw [two_mul,pow_add,w]
  field_simp
  ring

theorem budget (hb : 4 ≤ b) (hs : 2 ≤ s) (hi : i < b) :
    (i:ℝ)*w b s + (b:ℝ)^(2*s) * reserve b s < 1 := by
  have hb' : 2 ≤ b := by omega
  have bp : (4:ℝ) ≤ b := by exact_mod_cast hb
  have hh : (b:ℝ)^2 ≤ (b:ℝ)^s := pow_le_pow_right₀ (one_lt hb').le hs
  have hv : (1:ℝ) < (b:ℝ)^s := one_lt_pow₀ (one_lt hb') (by omega)
  have hl : (i:ℝ)+1 ≤ b := by exact_mod_cast hi
  have hw : (i:ℝ)*w b s < 1/2 := by
    have := denom hb' (show s ≠ 0 by omega)
    unfold w
    field_simp
    nlinarith
  have hr : (b:ℝ)^(2*s) * reserve b s < 1/2 := by
    have := denom hb' (Nat.succ_ne_zero s)
    rw [reserve,w,pow_succ,two_mul,pow_add]
    rw [pow_succ] at this
    field_simp
    nlinarith
  linarith

theorem after_lt (hb : 2 ≤ b) (hf : ∀ i, f i < b) (s : ℕ) :
    value f b - pref b f s < b*w b (s+1) := by
  have h := (gap hb hf (Nat.succ_pos s)).2
  rw [pref_step] at h
  have he : (f (s+1):ℝ)+1 ≤ b := by exact_mod_cast hf _
  linarith [mul_le_mul_of_nonneg_right he (w_pos hb (Nat.succ_pos s)).le]

end
end Multiplicity
