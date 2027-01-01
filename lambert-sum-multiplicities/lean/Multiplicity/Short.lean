module
public import Multiplicity.Frequency
public import LargeBases.Divisors

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

variable {n k p : ℕ} {u : ℝ}

theorem tau_nn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_prime (hp : p.Prime) : tau p = 2 := by
  simp [tau,hp.divisors,hp.ne_one.symm]

/-- A minimal divisor above u either is a single prime or falls below u². -/
theorem chunk (hn : 0 < n) (hu : 1 ≤ u) (hh : u < n) :
    ∃ d : ℕ, d ∣ n ∧ u < d ∧ (d.Prime ∨ (d:ℝ) ≤ u^2) := by
  classical
  let S := n.divisors.filter (fun d : ℕ => u < (d:ℝ))
  have hs : S.Nonempty := ⟨n,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩,hh⟩⟩
  let d := S.min' hs
  obtain ⟨hd,hd'⟩ := mem_filter.mp (show d ∈ S from min'_mem _ _)
  have h₀ := Nat.pos_of_mem_divisors hd
  have hd₁ : 1 < d := by exact_mod_cast hu.trans_lt hd'
  have hv (a : ℕ) (ha : a ∣ d) (ha' : a < d) : (a:ℝ) ≤ u := by
    by_contra! he
    exact ha'.not_ge (min'_le S a (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha.trans (Nat.mem_divisors.mp hd).1,hn.ne'⟩,he⟩))
  refine ⟨d,(Nat.mem_divisors.mp hd).1,hd',or_iff_not_imp_left.mpr ?_⟩
  intro hnp
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd₁.ne'
  have h₁ := hv p hpd (lt_of_le_of_ne (Nat.le_of_dvd h₀ hpd) (by rintro rfl; contradiction))
  have h₂ := hv (d/p) (Nat.div_dvd_of_dvd hpd) (Nat.div_lt_self h₀ hp.one_lt)
  rw [sq]
  simpa only [← Nat.cast_mul,Nat.mul_div_cancel' hpd] using
    mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (zero_le_one.trans hu)

theorem short_divisor (hn : 0 < n) (hu : 1 ≤ u) (hh : (n:ℝ) ≤ u^k) :
    ∃ d : ℕ, d ∣ n ∧ (d:ℝ) ≤ u^2 ∧ tau n ≤ (2*tau d)^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hh
    exact ⟨1,one_dvd _,by simpa using one_le_pow₀ (n:=2) hu,
      (tau_le_self _).trans (by rwa [pow_zero])⟩
  | succ k ih =>
    rcases le_or_gt (n:ℝ) u with hm|hm
    · exact ⟨n,dvd_refl _,hm.trans (by nlinarith),le_trans
        (by linarith [tau_nn n] : tau n ≤ 2*tau n) (by
          simpa using pow_le_pow_right₀ (show 1 ≤ 2*tau n by linarith [tau_ge_one hn])
            (show 1 ≤ k+1 by omega))⟩
    obtain ⟨a,ha,ha',hA⟩ := chunk hn hu hm
    obtain ⟨b,rfl⟩ := ha
    have hb : 0 < b := Nat.pos_of_mul_pos_left hn
    have hb' : (b:ℝ) ≤ u^k := by
      rw [Nat.cast_mul,pow_succ'] at hh
      exact (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hu)).mp
        ((mul_le_mul_of_nonneg_right ha'.le (Nat.cast_nonneg _)).trans hh)
    obtain ⟨d,hd,hd',hτ⟩ := ih hb hb'
    have aux (v : ℕ) (hv : v ∣ a*b) (hvs : (v:ℝ) ≤ u^2)
        (hv₁ : tau a ≤ 2*tau v) (hv₂ : tau d ≤ tau v) :
        ∃ z : ℕ, z ∣ a*b ∧ (z:ℝ) ≤ u^2 ∧ tau (a*b) ≤ (2*tau z)^(k+1) := by
      refine ⟨v,hv,hvs,(tau_mul a b).trans ?_⟩
      rw [pow_succ']
      exact mul_le_mul hv₁ (hτ.trans (pow_le_pow_left₀ (by linarith [tau_nn d])
        (by linarith) _)) (tau_nn b) (by linarith [tau_nn v])
    rcases le_or_gt (tau a) (2*tau d) with h|h
    · exact aux d (dvd_mul_of_dvd_right hd _) hd' h le_rfl
    have hd1 := tau_ge_one (Nat.pos_of_dvd_of_pos hd hb)
    exact aux a (dvd_mul_right _ _) (hA.resolve_left (fun ha => by linarith [tau_prime ha]))
      (by linarith) (by linarith)

def moment (s : Finset ℕ) (k : ℕ) := ∑ d ∈ s, tau d^k / d

theorem moment_nn (s : Finset ℕ) (k : ℕ) : 0 ≤ moment s k :=
  sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nn _) _) (Nat.cast_nonneg _)

theorem moment_step {s : Finset ℕ} (hs : Down s) (k : ℕ) :
    moment s (k+1) ≤ (moment s k)^2 := by
  let f : ℕ × ℕ → ℝ := fun z => tau z.1^k / z.1 * (tau z.2^k / z.2)
  have hsub : (s.biUnion (fun d => d.divisorsAntidiagonal)) ⊆ s ×ˢ s := by
    intro z hz
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact mem_product.mpr ⟨(hs d hd).2 z.1 ⟨z.2,he.symm⟩,
      (hs d hd).2 z.2 ⟨z.1,he.symm.trans (mul_comm _ _)⟩⟩
  have hdis : (s : Set ℕ).PairwiseDisjoint (fun d => d.divisorsAntidiagonal) := by
    intro d _ e _ hde
    exact disjoint_left.mpr fun z hz he => hde
      ((Nat.mem_divisorsAntidiagonal.mp hz).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp he).1)
  have hb : ∑ z ∈ s ×ˢ s, f z = (moment s k)^2 := by
    simp only [f,sum_product,moment,sq,sum_mul,mul_sum]
    exact sum_comm
  rw [moment,← hb]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f tau; positivity))
  rw [sum_biUnion hdis]
  refine sum_le_sum fun d hd => ?_
  have hh : tau d ≤ (d.divisorsAntidiagonal.card:ℝ) := by
    unfold tau
    rw [← Nat.image_fst_divisorsAntidiagonal]
    exact Nat.cast_le.mpr card_image_le
  rw [pow_succ',mul_div_assoc]
  refine (mul_le_mul_of_nonneg_right hh (div_nonneg (pow_nonneg (tau_nn d) k)
    (Nat.cast_nonneg _))).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
  unfold f
  rw [div_mul_div_comm,← Nat.cast_mul,← mul_pow,← he]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) (tau_mul _ _) _) (Nat.cast_nonneg _)

theorem moment_bound {s : Finset ℕ} (hs : Down s) (k : ℕ) :
    moment s k ≤ (harmonic s)^(2^k) := by
  induction k with
  | zero => simp [moment,harmonic,one_div]
  | succ k ih =>
    rw [pow_succ,pow_mul]
    exact (moment_step hs _).trans (pow_le_pow_left₀ (moment_nn _ _) ih 2)

end
end Multiplicity.Primes
