module
public import Mathlib

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {S : Finset ℕ} {p q a : ℕ} {x y : ℝ}

def sift (S : Finset ℕ) (a : ℕ) := ∀ p ∈ S, ¬ p ∣ a

def screened (S : Finset ℕ) (x y : ℝ) := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (sift S)

theorem screened_mem (hx : 0 ≤ x) :
    a ∈ screened S x y ↔ x < a ∧ (a:ℝ) ≤ y ∧ sift S a := by
  rw [screened,mem_filter,mem_Ioc,Nat.floor_lt hx]
  by_cases hy : 0 ≤ y
  · rw [Nat.le_floor_iff hy,and_assoc]
  · rw [Nat.floor_of_nonpos (le_of_not_ge hy)]
    by_cases ha : a = 0
    · simp [ha,hx.not_gt]
    · have : ¬ (a:ℝ) ≤ y := fun hh => hy ((Nat.cast_nonneg a).trans hh)
      simp [ha,this]

theorem screen_split (hp : p.Prime) (hs : ∀ t ∈ S, Nat.Prime t) (hn : p ∉ S)
    (hx : 0 ≤ x) (y : ℝ) :
    #(screened (insert p S) x y) + #(screened S (x/p) (y/p)) = #(screened S x y) := by
  have h₁ : screened (insert p S) x y = (screened S x y).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem_filter,screened_mem hx,sift,forall_mem_insert]
    tauto
  have h₂ : #(screened S (x/p) (y/p)) = #((screened S x y).filter (p ∣ ·)) := by
    have hh : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hi (a : ℕ) : a*p ∈ screened S x y ↔ a ∈ screened S (x/p) (y/p) := by
      rw [screened_mem hx,screened_mem (div_nonneg hx hh.le),div_lt_iff₀ hh,le_div_iff₀ hh,
        Nat.cast_mul]
      have he : sift S (a*p) ↔ sift S a := by
        refine ⟨fun h t ht hd => h t ht (dvd_mul_of_dvd_left hd p),fun h t ht hd => ?_⟩
        have he := ((hs t ht).dvd_mul.mp hd).resolve_left (h t ht)
        exact hn (((Nat.prime_dvd_prime_iff_eq (hs t ht) hp).mp he) ▸ ht)
      rw [he]
    refine card_bij (fun a _ => a*p) (fun a ha =>
      mem_filter.mpr ⟨(hi a).mpr ha,dvd_mul_left ..⟩) ?_ ?_
    · exact fun _ _ _ _ he => Nat.mul_right_cancel hp.pos he
    intro b hb
    obtain ⟨h,c,rfl⟩ := mem_filter.mp hb
    rw [mul_comm] at h
    exact ⟨c,(hi c).mp h,mul_comm ..⟩
  rw [h₁,h₂,add_comm,card_filter_add_card_filter_not]

def ratio (S : Finset ℕ) := ∏ p ∈ S, (1-(p:ℝ)⁻¹)

theorem screen_est (hs : ∀ t ∈ S, Nat.Prime t) (hx : 0 ≤ x) (hy : x ≤ y) :
    |(#(screened S x y):ℝ) - (y-x)*ratio S| ≤ 2^(#S) := by
  induction S using Finset.induction_on generalizing x y with
  | empty =>
    rw [show screened ∅ x y = Ioc ⌊x⌋₊ ⌊y⌋₊ by ext; simp [screened,sift]]
    simp [ratio,Nat.cast_sub (Nat.floor_mono hy)]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hx,Nat.floor_le (hx.trans hy),
      Nat.lt_floor_add_one x,Nat.lt_floor_add_one y]
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self ..)
    have ht : ∀ t ∈ S, Nat.Prime t := fun t h => hs t (mem_insert_of_mem h)
    have hh : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have h₁ := abs_le.mp (ih ht hx hy)
    have h₂ := abs_le.mp (ih ht (div_nonneg hx hh.le) (div_le_div_of_nonneg_right hy hh.le))
    have he := congrArg (Nat.cast (R:=ℝ)) (screen_split hp ht hn hx y)
    rw [Nat.cast_add] at he
    rw [card_insert_of_notMem hn,pow_succ,abs_le,ratio,prod_insert hn,← ratio]
    simp only [div_eq_mul_inv] at h₂ he
    constructor <;> linarith

end Subsum
