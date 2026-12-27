module
public import Patterns.Gap

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
open Real E257 E257.Sieve
open E257.Pool hiding modulus
open scoped Classical
variable {b Q C k R D n : ℕ} {f u : ℕ → ℤ} {U : Finset ℕ}

theorem space_exists {d : ℕ} (hd : 0 < d) (R : ℕ) :
    ∃ (U : Finset ℕ) (D : ℕ), Space U D R d ∧
    (∀ p : ℕ, p.Prime → p ≤ 2*1*R → p ∣ modulus U D) := by
  let U := d.primeFactors ∪ (range (2*1*R+1)).filter Nat.Prime
  let D := d+(d+2)*(R+R)+1
  have s : Space U D R d := by
    refine ⟨?_,subset_union_left,Nat.lt_succ_self _,hd.ne'⟩
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (mem_filter.mp h).2
  refine ⟨U,D,s,fun p hp hp' => ?_⟩
  have hm : p ∈ U := mem_union.mpr (.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
  exact (dvd_pow_self p s.power.ne').trans (dvd_prod_of_mem (fun p => p^D) hm)

theorem supply_aux (hb : 2 ≤ b) (hf : ∀ m, |f m| ≤ C)
    (hi : (Function.support f).Infinite) (hu : Integral b f Q u) :
    ∃ W R : ℕ, 0 < W ∧ 0 < R ∧
    ∀ᶠ t : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2*exp (rate R*t/3) →
      ∃ c e, Piece (Function.support f) B W ⌈2/rate R⌉₊ (rate R) t c e := by
  let k := Q*C+1
  have hk : 0 < k := by unfold k; omega
  have hpow : (Q:ℤ)*C < (b:ℤ)^k := by
    exact_mod_cast (show Q*C < b^k from (Nat.lt_succ_self _).trans
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb k)))
  obtain ⟨r,hr⟩ := eventually_atTop.1 late_bound
  obtain ⟨R,hR,hcost⟩ := ((eventually_ge_atTop (max r k)).and (inexpensive Q C b k)).exists
  have hk' : k ≤ R := le_trans (le_max_right _ _) hR
  obtain ⟨d,p,hd,hf',hp,hdp,hbig,he⟩ := switch_index hi ((4*R+3)^2)
  obtain ⟨U,D,s,hs⟩ := space_exists hd R
  have s' := s.sub (Nat.div_dvd_of_dvd hdp)
  obtain ⟨n,hn⟩ := s.produce k
  obtain ⟨n',hn'⟩ := s'.produce k
  have ht {a m : ℕ} (sa : Space U D R a) (hm : Row U D m k a) (j : ℕ) (hj : R < j) :
      (Nat.gcd (m+j) (modulus U D):ℝ) ≤ exp ((j:ℝ)/16) := by
    have hl := sa.late hm (by omega : 0 < j-k)
    rw [Nat.add_sub_of_le (by omega : k ≤ j)] at hl
    exact (Nat.cast_le.mpr hl).trans (hr j (by omega) (j-k) (by omega) (by omega))
  refine ⟨modulus U D,R,s.good,by omega,?_⟩
  filter_upwards [read_row hb hf hu hk' (by omega) hcost s hn hs (ht s hn),
    read_row hb hf hu hk' (by omega) hcost s' hn' hs (ht s' hn')] with t h1 h2
  intro B hB
  by_contra hno
  obtain ⟨m,h₁,hc⟩ := h1 B hB hno
  obtain ⟨m',h₂,hc'⟩ := h2 B hB hno
  refine impossible hu hb hk hk' (z:=f d) ?_ ?_ hf'
    ((mul_le_mul_of_nonneg_left (hf d) (by positivity)).trans_lt hpow) h₁ h₂
  · rw [hc k hk hk',hc' k hk hk',s.signal hn,s'.signal hn']
    exact he
  · intro j hj hj' hne
    rw [hc j hj hj',hc' j hj hj',s.off hn hp hdp hn' hj' hk' hne hbig]

/-- Signed analogue of Hong's supply theorem. -/
theorem abundant (hb : 2 ≤ b) (hf : ∀ m, |f m| ≤ C)
    (hi : (Function.support f).Infinite) (hu : Integral b f Q u) :
    ∃ W t₀ : ℕ, ∃ η : ℝ, 0 < W ∧ 0 < t₀ ∧ 0 < η ∧
      Abundant (Function.support f) W t₀ η := by
  obtain ⟨W,R,hW,hR,hr⟩ := supply_aux hb hf hi hu
  have hη := (rate_ok hR).1
  let t₀ := ⌈2/rate R⌉₊
  refine ⟨W,t₀,rate R,hW,Nat.ceil_pos.mpr (by positivity),hη,?_⟩
  unfold Abundant
  filter_upwards [tendsto_log_atTop.eventually hr,
    tendsto_log_atTop.eventually (ample hη W t₀),eventually_gt_atTop (0:ℝ)] with M h1 h2 hM
  intro B hB
  rw [Real.rpow_def_of_pos hM,show log M * (rate R/3) = rate R*log M/3 by ring] at hB
  obtain ⟨c,hc,E,hE,hpiece,hsep⟩ := common hW h1 hB h2
  refine ⟨c,hc,E,?_,hpiece,hsep⟩
  rw [Real.rpow_def_of_pos hM,show log M * (rate R/4) = rate R*log M/4 by ring]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hE)

end Switch

#print axioms Patterns.Switch.abundant

end Patterns
