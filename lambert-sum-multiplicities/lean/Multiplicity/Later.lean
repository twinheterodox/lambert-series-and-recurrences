module
public import Multiplicity.Offset

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {d D U B V h r W a b c j y L : ℕ} {i : Row}

def allowance (L j : ℕ) := ((L:ℝ)+j)*(1+j)*(2*j+4)^2*(1+j)

theorem tame_allowance (L : ℕ) : Tame (allowance L) := by
  have ht := (constant 1 zero_le_one).add index
  exact ((((constant L (by positivity)).add index).mul ht).mul
    ((((constant 2 (by norm_num)).mul index).add (constant 4 (by norm_num))).pow 2)).mul ht

theorem Frame.later (g : Frame D d U B V h r) (hl : d ≤ L) :
    Later (modulus U B V h) r h (allowance L) := by
  intro i hi j hj
  have hu := g.start.of_dvd (dvd_mul_right U B)
  have hb := g.start.of_dvd (dvd_mul_left B U)
  have hh : h ≡ 0 [MOD h] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have aux {y a b : ℕ} (ha : a ≤ L) (hc : b ≤ 1) (he : y ≡ a [MOD U])
      (hf : y ≡ 1 [MOD B]) (hg : y ≡ b [MOD h])
      (hv : (y+j).gcd (V^2) ≤ (2*j+4)^2) :
      ((y+j).gcd (modulus U B V h):ℝ) ≤ allowance L j := by
    rw [g.factor he hf hg]
    unfold allowance
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      ((Nat.gcd_le_left U (by omega : 0 < a+j)).trans (Nat.add_le_add_right ha j))
      (Nat.gcd_le_left B (by omega : 0 < 1+j))) hv)
      ((Nat.gcd_le_left h (by omega : 0 < b+j)).trans (Nat.add_le_add_right hc j))
  have ha : 1 ≤ L := g.large.trans_le hl
  have hs := g.mid.of_dvd (dvd_pow_self V (by decide : 2≠0))
  rcases i with ⟨c,k⟩
  have hm : c = 1 ∨ c = h := by simpa using (mem_product.mp hi).1
  rcases hm with rfl|rfl <;> cases k <;> simp only [fixed,poly,one_mul,Bool.false_eq_true,↓reduceIte]
  · exact aux ha le_rfl hu hb g.last
      ((bounded g.v (hs.add_right j) (by omega)).trans (Nat.pow_le_pow_left (by omega) _))
  · exact aux ha le_rfl (by simpa using hu.pow 2) (by simpa using hb.pow 2)
      (by simpa using g.last.pow 2) ((bounded g.v ((hs.pow 2).add_right j)
        (by positivity)).trans (Nat.pow_le_pow_left (by norm_num; omega) _))
  · exact aux ((Nat.sub_le d 1).trans hl) (by decide : 0 ≤ 1) (by simpa using g.first.mul hu)
      (by simpa using g.second.mul hb) (by simpa using hh.mul g.last)
      ((offset g.v hj 2 (by decide) g.mixed).trans (Nat.pow_le_pow_left (by omega) _))
  · exact aux ((Nat.sub_le d 1).trans hl) (by decide : 0 ≤ 1)
      (by simpa using g.first.mul (hu.pow 2)) (by simpa using g.second.mul (hb.pow 2))
      (by simpa using hh.mul (g.last.pow 2)) ((offset g.v hj 1 (by decide)
        (by simpa using g.marked)).trans (Nat.pow_le_pow_left (by omega) _))

end
end Multiplicity.Primes
