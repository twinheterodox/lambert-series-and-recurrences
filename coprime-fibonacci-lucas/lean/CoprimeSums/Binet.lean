module

public import CoprimeSums.Joint

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F] {σ : F →+* ℂ} {α δ : F}

def seqU (α δ : F) (n : ℕ) := (α^n-(δ/α)^n)/(α-δ/α)
def seqV (α δ : F) (n : ℕ) := α^n+(δ/α)^n

theorem small_beta (h : Base σ α) (hd : δ = 1 ∨ δ = -1) : ‖σ (δ/α)‖ < 1 := by
  rcases hd with rfl|rfl <;> simpa using h.inv

theorem nonzero (h : Base σ α) (hd : δ = 1 ∨ δ = -1) {n : ℕ} (hn : 0 < n) :
    α^n-(δ/α)^n ≠ 0 ∧ α^n+(δ/α)^n ≠ 0 := by
  have hne : ‖σ ((δ/α)^n)‖ < ‖σ (α^n)‖ := by
    rw [map_pow,map_pow,norm_pow,norm_pow]
    exact (pow_lt_one₀ (norm_nonneg _) (small_beta h hd) hn.ne').trans (one_lt_pow₀ h.large hn.ne')
  constructor
  · exact sub_ne_zero.mpr fun he => hne.ne (by rw [he])
  · intro he
    rw [eq_neg_of_add_eq_zero_left he,map_neg,norm_neg] at hne
    exact lt_irrefl _ hne

theorem seq_nonzero (h : Base σ α) (hd : δ = 1 ∨ δ = -1) {n : ℕ} (hn : 0 < n) :
    seqU α δ n ≠ 0 ∧ seqV α δ n ≠ 0 := by
  have h1 : α-δ/α ≠ 0 := by simpa only [pow_one] using (nonzero h hd Nat.one_pos).1
  exact ⟨div_ne_zero (nonzero h hd hn).1 h1,(nonzero h hd hn).2⟩

theorem lucas_four (h : Base σ α) (hd : δ = 1 ∨ δ = -1) {n : ℕ} (hn : Odd n) (u v : F) :
    u / seqU α δ n + v / seqV α δ n =
      four α ((α-δ/α)*u + v) (δ*((α-δ/α)*u-v)) n := by
  let z := α⁻¹^n
  have hd' : (δ/α)^n = δ*z := by
    rw [div_eq_mul_inv,mul_pow]
    rcases hd with rfl|rfl <;> simp [z,hn.neg_pow]
  have h4 : 1-z^4 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hl := pow_lt_one₀ (norm_nonneg _) h.inv (show n*4 ≠ 0 by have := hn.pos; positivity)
    rw [pow_mul,←norm_pow,←norm_pow,←map_inv₀,←map_pow,←map_pow,←show 1 = (α⁻¹^n)^4 from he,
      map_one,norm_one] at hl
    exact lt_irrefl _ hl
  obtain ⟨ha,hb⟩ := nonzero h hd hn.pos
  unfold seqU seqV four
  rw [div_div_eq_mul_div,div_add_div _ _ ha hb]
  apply (div_eq_div_iff (mul_ne_zero ha hb) h4).mpr
  rw [hd']
  change (u * (α - δ / α) * (α^n + δ*z) + (α^n - δ*z) * v) * (1 - z^4) =
    (((α-δ/α)*u+v)*z + δ*((α-δ/α)*u-v)*z^3)*((α^n-δ*z)*(α^n+δ*z))
  have hv : α^n = z⁻¹ := by rw [show z=α⁻¹^n from rfl,inv_pow,inv_inv]
  have hz0 : z ≠ 0 := by unfold z; exact pow_ne_zero _ (inv_ne_zero h.ne)
  rw [hv]
  rcases hd with rfl|rfl <;> field_simp <;> ring
end CoprimeSums
