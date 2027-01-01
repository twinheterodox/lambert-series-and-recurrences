module
public import Multiplicity.Pick
public import Multiplicity.Consequences

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

theorem cheap (p : ℕ) : Light (cost p) p := ⟨_,(fees p).hasSum,le_rfl⟩

theorem cost_step (p : ℕ) : cost p = tau (p+1)+cost (p+1)*(1/2) := by
  rw [cost,(fees _).tsum_eq_zero_add,cost,← tsum_mul_right]
  congr 1
  · simp [fee]
  exact tsum_congr fun j => by simp only [fee,pow_succ,show p+(j+1) = p+1+j by omega,mul_assoc]

theorem light_late (pnt : DyadicPNT) (bv : Maynard) :
    ∃ K, ∀ᶠ n : ℕ in atTop, ∃ p, Nat.Prime p ∧ n < p ∧ p < 2*n ∧ Light K p := by
  let W := Nat.factorial 16
  have ha : ∀ d, 1 ≤ d → d ≤ 16 → d ∣ W := fun _ hd h => Nat.dvd_factorial hd h
  have hb : ∀ i ∈ rows 1, fixed W 1 i 1 = 2 := by
    rintro ⟨a,y⟩ hi
    have he := Nat.eq_one_of_dvd_one (row_dvd hi)
    change a = 1 at he
    subst a
    simpa [fixed,poly] using Nat.gcd_eq_left (ha 2 (by decide) (by decide))
  have hc : Clean W 1 1 :=
    ⟨fun p hp => ha p hp.pos,fun i hi => by rw [hb i hi]; exact ha _ (by decide) (by decide)⟩
  have hl : Later W 1 1 (fun _ => W) :=
    fun _ _ _ _ => Nat.cast_le.mpr (Nat.gcd_le_right _ (Nat.factorial_pos _))
  refine ⟨(2:ℝ)*2^quota+8*cap (fun _ => W),?_⟩
  filter_upwards [sampling pnt bv (Nat.factorial_pos 16) (by decide : 0<1)
    (one_dvd W) (Nat.coprime_one_left W) hc hl (constant _ (by positivity)) 1] with n hs
  obtain ⟨p,hpn,hpn',hp,_,h⟩ := hs
  have hm : (1,false) ∈ rows 1 := by simp [rows]
  obtain ⟨⟨k,hk,hk'⟩,v,hv,he⟩ := h _ hm
  rw [hb _ hm] at he
  simp only [poly,Bool.false_eq_true,↓reduceIte,one_mul] at he hk
  have hτ : tau (p+1) ≤ 2*2^quota := by
    rw [← he]
    exact (tau_mul _ _).trans (mul_le_mul (tau_le_self 2 |>.trans_eq (by norm_num))
      ((E257.tau_pow hv.pos).trans (pow_le_pow_right₀ (by norm_num) hv.len)) (tau_nn _) (by norm_num))
  refine ⟨p,hp,hpn,hpn',_,(fees p).hasSum,?_⟩
  change cost p ≤ _
  have hcost : cost (p+1) = k := (fees _).hasSum.unique hk
  rw [cost_step]
  exact add_le_add hτ ((mul_le_of_le_one_right (cost_nn _) (by norm_num)).trans (hcost.le.trans hk'))

theorem supply (pnt : DyadicPNT) (bv : Maynard) : ∃ K, Supply K := by
  obtain ⟨K,hK⟩ := light_late pnt bv
  obtain ⟨N,hn⟩ := eventually_atTop.1 hK
  let B := ∑ p ∈ range (2*N), cost p
  refine ⟨max K B,fun n hn' => ?_⟩
  rcases le_or_gt N n with h|h
  · obtain ⟨p,hp,hl,hu,t,ht,hk⟩ := hn n h
    exact ⟨p,hp,hl,hu,t,ht,hk.trans (le_max_left _ _)⟩
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hu' : p < 2*n := by
    by_contra! he
    have hd : 2 ∣ p := by rw [hu.antisymm he]; exact dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  exact ⟨p,hp,hl,hu',_,(fees p).hasSum,(single_le_sum (f:=cost) (fun i _ => cost_nn i)
    (mem_range.mpr (by omega : p < 2*N))).trans (le_max_right _ B)⟩

end
end Multiplicity.Primes
