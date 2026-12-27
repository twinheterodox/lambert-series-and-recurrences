module
public import Subsum.Spacing

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {α β : Type*} {S : Finset α} {U : Finset β} {m X L v s : ℕ}
  {f : α → ℕ → ℝ}

theorem sum_flag (S : Finset α) (P : α → Prop) :
    ∑ a ∈ S, flag (P a) = (#(S.filter P) : ℝ) := by simp [flag]

theorem radius_nn (m X L v s : ℕ) (f : ℕ → ℝ) : 0 ≤ radius m X L v s f :=
  add_nonneg (mul_nonneg (by positivity) (up _).le) (sum_nonneg fun _ _ =>
    mul_nonneg (sum_nonneg fun _ _ => flag_nn _) (up _).le)

def numBad (S : Finset α) (f : α → ℕ → ℝ) (m X L v s : ℕ) :=
  ∑ a ∈ S, flag (Bad m X L v s (f a))

def Fresh (S : Finset α) (f : α → ℕ → ℝ) (m L v s : ℕ) :=
  ∃ (U : Finset (Finset ℕ)) (move : Finset ℕ → α → α), #U = 2^L ∧
    (∀ b ∈ U, Set.BijOn (move b) S S) ∧
    (∀ a ∈ S, ∀ b ∈ U, ∀ i < v, Reach m v s i → f (move b a) i = f a i) ∧
    (∀ a ∈ S, ∀ b ∈ U, ∀ d ∈ U, |f (move b a) v - f (move d a) v| ≤ 1 ∧
      (b ≠ d → u L ≤ |f (move b a) v - f (move d a) v|))

theorem fresh_bound (h : Fresh S f m L v s) (X : ℕ) (hs : s < v) (hl : s ≤ L) :
    numBad S f m X L v s ≤ (#S:ℝ) * ((32*(X+2:ℝ)+8)*u s) +
      32 * cost m v s (numBad S f m X L) := by
  obtain ⟨U,g,hu,hg,hi,hd⟩ := h
  let P (b : Finset ℕ) (a : α) := Bad m X L v s (f (g b a))
  have bound (a) (ha : a ∈ S) : (∑ b ∈ U, flag (P b a)) * u L ≤
      32*radius m X L v s (f a) + 8 * u s := by
    obtain ⟨c,hc⟩ := centered (f a) m X hs hl
    rw [sum_flag U (fun b => P b a)]
    refine le_trans (periodic_packed (p:=fun b => f (g b a) v) (c:=c) (up L)
      (fun b hb d hd' => (hd a ha b (mem_filter.mp hb).1 d (mem_filter.mp hd').1).2)
      (fun b hb d hd' => (hd a ha b (mem_filter.mp hb).1 d (mem_filter.mp hd').1).1)
      (radius_nn ..) fun b hb => hc _ (hi a ha b (mem_filter.mp hb).1) (mem_filter.mp hb).2)
      (by linarith [anti hl])
  have ht := sum_le_sum bound
  rw [← sum_mul,sum_comm] at ht
  have he (b) (hb : b ∈ U) : ∑ a ∈ S, flag (P b a) = numBad S f m X L v s :=
    sum_nbij (g b) (hg b hb).mapsTo (hg b hb).injOn (hg b hb).surjOn (fun _ _ => rfl)
  rw [sum_congr rfl he,sum_const,hu,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_right_comm,show (2:ℝ)^L * u L = 1 by simp [u],one_mul] at ht
  have hc : ∑ a ∈ S, cost m v s (fun i r => flag (Bad m X L i r (f a))) =
      cost m v s (numBad S f m X L) := by
    unfold cost numBad
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul,sum_comm]
  unfold radius at ht
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,hc,sum_const,sum_const] at ht
  simp only [nsmul_eq_mul] at ht
  linarith

end Subsum
