module

public import RareRepeats.LambertVariation.Population

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve.Sample
open Finset Real
open scoped Classical

variable (D : Sample) {d g s n : ℕ}

theorem mem : n ∈ D.pool ↔ n < D.R ∧ D.pass n := by simp [pool]

theorem gcd_at (h : n ∈ D.pool) (s : ℕ) :
    (n+s).gcd D.W = (D.a+s).gcd D.W :=
  (((D.mem.mp h).2.1).add_right s).gcd_eq

theorem class_count (d a : ℕ) (hd : 0 < d) :
    (∑ n ∈ D.pool, mark (n ≡ a [MOD D.W*d])) ≤
      D.base * (2*penalty d/d + exp (-59000*D.t)) := by
  have h : (∑ n ∈ D.pool, mark (n ≡ a [MOD D.W*d])) ≤
      test D.R (D.W*d) a (allow D.A D.S) := by
    rw [pool,sum_filter,test]
    apply sum_le_sum
    intro n _
    split
    · rename_i hp
      rw [allow,mark_yes hp.2,mul_one]
    · exact mul_nonneg (mark_nn _) (mark_nn _)
  rw [mul_add]
  exact h.trans ((D.legal.upper D.ht D.R D.W a d D.hw D.coprime hd).trans
    (add_le_add le_rfl D.remainder))

theorem reduced_class {r : ℕ} (hn : n ∈ D.pool) (hr : r ∈ D.pool)
    (hg : (D.a+s).gcd D.W = g) (hd : d ∣ (n+s)/g) (he : d ∣ (r+s)/g) :
    n ≡ r [MOD D.W*d] := by
  have hn' := (D.gcd_at hn s).trans hg
  have hr' := (D.gcd_at hr s).trans hg
  have h₁ : g*d ∣ n+s := by
    rw [← hn'] at hd ⊢
    exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp hd
  have h₂ : g*d ∣ r+s := by
    rw [← hr'] at he ⊢
    exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)).mp he
  have hz : g ≠ 0 := by rw [← hn']; exact (Nat.gcd_pos_of_pos_right _ D.hw).ne'
  have h₃ : D.W.gcd (g*d) = g := by
    apply Nat.dvd_antisymm
    · exact (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) h₁)
        (Nat.gcd_dvd_left _ _)).trans hn'.dvd
    · exact Nat.dvd_gcd (hn' ▸ Nat.gcd_dvd_right _ _) (dvd_mul_right ..)
  have h₄ : D.W.lcm (g*d) = D.W*d := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz)
    have H := Nat.gcd_mul_lcm D.W (g*d)
    rw [h₃] at H
    rw [H];ring
  rw [← h₄,← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨((D.mem.mp hn).2.1).trans ((D.mem.mp hr).2.1).symm,
    Nat.ModEq.add_right_cancel' s ((Nat.modEq_zero_iff_dvd.mpr h₁).trans
      (Nat.modEq_zero_iff_dvd.mpr h₂).symm)⟩

theorem incidence (hg : (D.a+s).gcd D.W = g) (hd : 0 < d) :
    (∑ n ∈ D.pool, mark (d ∣ (n+s)/g)) ≤
      D.base * (2*penalty d/d + exp (-59000*D.t)) := by
  by_cases h : ∃ n ∈ D.pool, d ∣ (n+s)/g
  · obtain ⟨r,hr,he⟩ := h
    exact le_trans (sum_le_sum fun _ hn => mark_le fun h' => D.reduced_class hn hr hg h' he)
      (D.class_count d r hd)
  · refine le_trans ?_ (D.class_count d 0 hd)
    exact sum_le_sum fun n hn => mark_le fun hd' => False.elim (h ⟨n,hn,hd'⟩)

end LambertVariation.Sieve.Sample
