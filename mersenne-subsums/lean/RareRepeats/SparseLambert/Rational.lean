module

public import RareRepeats.SparseLambert.Obstruction

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem at_zero (b : ℕ) (a : ℕ → ℤ) : value b a = series b a 0 := by
  simp [value,series,term,kernel,div_eq_mul_inv]

theorem absolute (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    Summable (fun e => |(a e : ℝ) / ((b:ℝ)^e-1)|) := by
  simpa [term,kernel,div_eq_mul_inv] using (convergence b a hb ha 0).abs

theorem rational_iff (b : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (ha : Summable (mass a)) :
    (∃ q : ℚ, value b a = q) ↔ {e | a e ≠ 0}.Finite := by
  constructor
  · rintro ⟨q,hq⟩
    have hg : Grid q.den (series b a 0) := by
      use q.num
      rw [← at_zero,hq,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]
    obtain ⟨N,hN⟩ := exists_nat_gt ((q.den:ℝ)*(1+2 * ∑' j, mass a j))
    apply (Set.finite_Iic (N+1+(2^20)^2+16*256^256)).subset
    intro d hd
    change a d ≠ 0 at hd
    rw [Set.mem_Iic]
    by_contra! hl
    apply hd
    exact vanish b q.den d a hb q.den_pos ha hg (by omega)
      (Nat.le_sqrt'.mpr (by omega)) (by omega)
      (hN.trans_le (by exact_mod_cast (by omega : N ≤ d)))
  · intro hf
    use ∑ e ∈ hf.toFinset, (a e : ℚ) / ((b:ℚ)^e-1)
    unfold value
    rw [tsum_eq_sum (s := hf.toFinset) (fun e he => by
      have hz : a e = 0 := by simpa using he
      simp [hz])]
    push_cast
    rfl

end SparseLambert
