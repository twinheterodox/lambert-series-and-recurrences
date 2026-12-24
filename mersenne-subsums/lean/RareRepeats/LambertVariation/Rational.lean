module

public import RareRepeats.LambertVariation.Rise

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset

/-- Clear one denominator for every reading simultaneously. -/
structure Sequence (b : ℕ) (f : ℕ → ℤ) where
  hb : 2 ≤ b
  C : ℕ
  bound : ∀ d, |f d| ≤ C
  nonneg : ∀ d, 0 ≤ f d
  infinite : {d | f d ≠ 0}.Infinite
  L : ℕ
  pos : 0 < L
  integral : AllWhole b (fun y => (L:ℤ) * contribution f y)

variable {f : ℕ → ℤ} {C b m : ℕ}

theorem Sequence.of_rat (hb : 2 ≤ b) (hf : ∀ d, |f d| ≤ C) (hn : ∀ d, 0 ≤ f d)
    (hi : {d | f d ≠ 0}.Infinite) (hq : ∃ q : ℚ, value b f = q) :
    Nonempty (Sequence b f) := by
  obtain ⟨q,hq⟩ := hq
  refine ⟨⟨hb,C,hf,hn,hi,q.den,q.den_pos,Whole.tails ⟨q.num,?_⟩ hb⟩⟩
  have he : (q.den:ℝ) * value b f = (q.num:ℝ) := by
    have hq' : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [hq,Rat.cast_def]
    field_simp
  rw [← he]
  simpa only [Int.cast_mul,Int.cast_natCast,mul_div_assoc] using
    (expansion hb hf).2.mul_left (q.den:ℝ)

namespace Sequence

variable (A : Sequence b f)

include A in
theorem sum (m : ℕ) :
    HasSum (fun i : ℕ => (contribution f (m+(i+1)):ℝ) / (b:ℝ)^(i+1))
      (reading b f m) := by
  have hs := (summable_nat_add_iff m).mpr (expansion A.hb A.bound).2.summable
  have h0 : (b:ℝ) ≠ 0 := by have := A.hb; positivity
  refine Summable.hasSum ((hs.mul_left ((b:ℝ)^m)).congr ?_)
  intro i
  rw [add_comm i m,add_assoc,pow_add]
  field_simp

theorem whole (m : ℕ) : ∃ z : ℤ, (A.L:ℝ)*reading b f m = z := by
  obtain ⟨z,hz⟩ := A.integral m
  refine ⟨z,((A.sum m).mul_left (A.L:ℝ)).unique ?_⟩
  simpa only [Int.cast_mul,Int.cast_natCast,mul_div_assoc] using hz

theorem gap (hm : 0 < m) :
    1 ≤ (A.L:ℝ) * (reading b f m - reading b f 0) := by
  have h := mul_lt_mul_of_pos_left (reading_rise A.hb A.bound A.nonneg A.infinite hm)
    (show 0 < (A.L:ℝ) by exact_mod_cast A.pos)
  obtain ⟨x,hx⟩ := A.whole m
  obtain ⟨y,hy⟩ := A.whole 0
  rw [hx,hy] at h
  rw [mul_sub,hx,hy]
  have h' : y < x := by exact_mod_cast h
  exact_mod_cast (show (1:ℤ) ≤ x-y by omega)

end Sequence
end LambertVariation
