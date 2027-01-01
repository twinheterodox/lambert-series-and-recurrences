module
public import Multiplicity.Frame

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {d D U B V h r W a b c j y : ℕ} {i : Row}

theorem Frame.factor (g : Frame D d U B V h r) (ha : y ≡ a [MOD U])
    (hb : y ≡ 1 [MOD B]) (hc : y ≡ b [MOD h]) (j : ℕ) :
    (y+j).gcd (modulus U B V h) =
      (a+j).gcd U * (1+j).gcd B * (y+j).gcd (V^2) * (b+j).gcd h := by
  rw [modulus,g.sep.gcd_mul,g.cop.gcd_mul,g.pair.gcd_mul,
    (ha.add_right j).gcd_eq,(hb.add_right j).gcd_eq,(hc.add_right j).gcd_eq]

theorem Frame.mixed (g : Frame D d U B V h r) : (2*(h*r)+1) ≡ V [MOD V^2] := by
  have he := (g.mid.mul_left h).mul_left 2
  rw [show 2*(h*2)=4*h by ring] at he
  simpa [Nat.sub_add_cancel g.v] using (he.trans g.mark).add_right 1

theorem Frame.marked (g : Frame D d U B V h r) : h*r^2+1 ≡ V [MOD V^2] := by
  have he := (g.mid.pow 2).mul_left h
  rw [show h*2^2=4*h by ring] at he
  simpa [Nat.sub_add_cancel g.v] using (he.trans g.mark).add_right 1

theorem sq_gcd (x V : ℕ) (hv : 0 < V) : x.gcd (V^2) ≤ (x.gcd V)^2 := by
  let a := x.gcd (V^2)
  have hd : a ∣ a.gcd V * a.gcd V :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (by rw [← sq]; exact Nat.gcd_dvd_right _ _)
  have he : a.gcd V = x.gcd V := by
    unfold a
    rw [Nat.gcd_assoc,Nat.gcd_eq_right (dvd_pow_self _ (by decide : 2 ≠ 0))]
  rw [he,← sq] at hd
  exact Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_right _ hv) _) hd

theorem bounded (hv : 0 < V) (ha : y ≡ a [MOD V]) (hp : 0 < a) :
    y.gcd (V^2) ≤ a^2 := by
  refine (sq_gcd y V hv).trans ?_
  rw [ha.gcd_eq]
  exact Nat.pow_le_pow_left (Nat.gcd_le_left _ hp) _

theorem offset (hv : 0 < V) (hj : 2 ≤ j) (k : ℕ) (hk : 0 < k)
    (he : k*y+1 ≡ V [MOD V^2]) :
    (y+j).gcd (V^2) ≤ (k*j-1)^2 := by
  have hm : k*(y+j) ≡ k*j-1 [MOD V] := by
    have hh : k*y+1 ≡ 0 [MOD V] := (he.of_dvd (dvd_pow_self _ (by decide : 2≠0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have ha : 1 ≤ k*j := by nlinarith
    rw [show k*(y+j)=k*y+1+(k*j-1) by rw [mul_add]; omega]
    simpa using hh.add_right (k*j-1)
  have hg : (y+j).gcd V ∣ k*j-1 :=
    (hm.dvd_iff (Nat.gcd_dvd_right _ _)).mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  exact (sq_gcd _ _ hv).trans (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.sub_pos_of_lt (by nlinarith)) hg) _)

end
end Multiplicity.Primes
