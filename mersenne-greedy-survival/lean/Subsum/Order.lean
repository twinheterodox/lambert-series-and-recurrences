module
public import Mathlib

@[expose] public section

noncomputable section
namespace Subsum
open Finset

/-! Full-order certificates. Computation uses only kernel reduction of small
natural number powers and remainders. -/
def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e % p
  | d+1, e => ((residue p a d (e / 16))^16 * a^(e%16)) % p

theorem residue_ok (p a d e : ℕ) : residue p a d e = a^e % p := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    rw [residue,ih,Nat.mul_mod,Nat.pow_mod (a^(e/16) % p),Nat.mod_mod,
      ← Nat.pow_mod,← Nat.mul_mod,← pow_mul,← pow_add,Nat.div_add_mod']

def Test (p a i : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ i → residue p a 16 ((p-1)/q) ≠ 1

theorem baseTest {p a : ℕ} : Test p a 1 :=
  fun _ hq hd => (hq.not_dvd_one hd).elim

theorem moreTest {p a q m : ℕ} (k : ℕ) (hq : q.Prime)
    (h : (residue p a 16 ((p-1)/q) == 1) = false)
    (t : Test p a m) : Test p a (q^k*m) := by
  intro r hr hd
  rcases hr.dvd_mul.mp hd with hg|hg
  · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hg)
    subst r
    exact of_decide_eq_false (by simpa using h)
  exact t r hr hg

theorem fullOrder (p a : ℕ) (hp : 1 < p) (h : residue p a 16 (p-1) = 1)
    (t : Test p a (p-1)) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [residue_ok] at h
    rw [← Nat.cast_pow,← ZMod.natCast_mod,h,Nat.cast_one]
  intro q hq hd he
  have hh := t q hq hd
  rw [residue_ok] at hh
  apply hh
  rw [← Nat.cast_pow] at he
  simpa only [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp] using congrArg ZMod.val he

end Subsum
