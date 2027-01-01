module
public import Multiplicity.Chain

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

variable {S U : Finset ℕ} {R : Rules} {s : Bands} {W p : ℕ} {Z₀ : ℝ}

def unitFactor (p : ℕ) := 1-(p:ℝ)⁻¹

theorem unit_nn (hp : p.Prime) : 0 ≤ unitFactor p :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.pos))

theorem strip_prod (hs : Down S) (hu : ∀ p ∈ U, Nat.Prime p) :
    harmonic S * ∏ p ∈ U, unitFactor p ≤ harmonic (strip S U) := by
  induction U using Finset.induction_on with
  | empty => simp [strip]
  | @insert p U hn ih =>
    have hp := hu p (by simp)
    have ht := ih (fun i hi => hu i (mem_insert_of_mem hi))
    have hh := strip_one (strip_down hs U) hp.two_le
    have he : strip S (insert p U) = (strip S U).filter (fun d => ¬p ∣ d) := by
      ext x
      simp only [strip,mem_filter,forall_mem_insert]
      tauto
    rw [he,prod_insert hn,mul_comm (unitFactor p),← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ht (unit_nn hp)).trans ?_
    have h₀ : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    apply (mul_le_mul_iff_right₀ h₀).mp
    rw [← mul_assoc,mul_comm (p:ℝ),mul_assoc,unitFactor,
      show (p:ℝ)*(1-(p:ℝ)⁻¹) = p-1 by field_simp]
    rwa [mul_comm]

theorem harmonic_prod (hu : ∀ p ∈ U, Nat.Prime p) (hz : 1 < Z₀)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Z₀ → p ∈ U) :
    log Z₀ * ∏ p ∈ U, unitFactor p ≤ 1 := by
  let S := Icc 1 ⌊Z₀⌋₊
  have hh : strip S U ⊆ {1} := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    rw [mem_singleton]
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact h _ (hc p hp ((Nat.cast_le.mpr ((Nat.le_of_dvd h1 hpd).trans h2)).trans
      (Nat.floor_le (by linarith)))) hpd
  refine (mul_le_mul_of_nonneg_right (harmonic_floor_lower _ (zero_lt_one.trans hz))
    (prod_nonneg (fun p hp => unit_nn (hu p hp)))).trans
    ((strip_prod (down_interval _) hu).trans ?_)
  have he : harmonic (strip S U) ≤ harmonic {1} :=
    sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)
  simpa [harmonic] using he

theorem totient_prod (W : ℕ) :
    (W:ℝ)*(∏ p ∈ W.primeFactors, unitFactor p) = W.totient := by
  have he : (W.totient:ℝ)*(∏ p ∈ W.primeFactors, (p:ℝ)) =
      W*(∏ p ∈ W.primeFactors, ((p:ℝ)-1)) := by
    have hh := congrArg (Nat.cast (R:=ℝ)) (Nat.totient_mul_prod_primeFactors W)
    rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_mul,Nat.cast_prod] at hh
    rw [hh]
    exact congrArg ((W:ℝ)*·) (prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos,Nat.cast_one])
  have ht : 0 < ∏ p ∈ W.primeFactors, (p:ℝ) :=
    prod_pos fun _ hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  apply mul_right_cancel₀ ht.ne'
  rw [he,mul_assoc,← prod_mul_distrib]
  apply congrArg ((W:ℝ)*·)
  refine prod_congr rfl fun p hp => ?_
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  unfold unitFactor
  field_simp

def inclZero (R : Rules) : Rules := fun p => insert 0 (R p)

theorem model_eq (hp : p.Prime) (h : 0 ∉ R p) :
    1 - frac (inclZero R) p = (1 - prob R p) * unitFactor p := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  rw [frac,inclZero,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,prob,
    Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one,unitFactor]
  field_simp
  ring

theorem comparison (h : Valid (inclZero R) s) (hw : 0 < W)
    (hr : ∀ p : ℕ, p.Prime → 0 ∉ R p)
    (hz : 1 < Z₀) (hwz : (W:ℝ) ≤ Z₀)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Z₀ → p ∈ mods s) :
    log Z₀ * W.totient * mass (inclZero R) (remove s W) ≤
      W * density R (remove s W) := by
  let U := (mods s).toFinset
  have hu : ∀ p ∈ U, Nat.Prime p := fun p hp => h.prime p (List.mem_toFinset.mp hp)
  have hsub : W.primeFactors ⊆ U := by
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact List.mem_toFinset.mpr (hc p hpr ((Nat.cast_le.mpr (Nat.le_of_dvd hw hpd)).trans hwz))
  have he : (mods (remove s W)).toFinset = U \ W.primeFactors := by
    ext p
    rw [mods_remove,List.mem_toFinset,List.mem_filter,mem_sdiff]
    by_cases hp : p ∈ mods s
    · have hpr := h.prime p hp
      simp [keep,U,hp,Nat.mem_primeFactors,hpr,hw.ne']
      exact Nat.coprime_comm.trans hpr.coprime_iff_not_dvd
    · simp [U,hp]
  have h₀ := h.remove_mod W
  have hh := harmonic_prod hu hz (fun p hp hz' => List.mem_toFinset.mpr (hc p hp hz'))
  have hp : 0 ≤ density R (remove s W) := by
    unfold density avoid
    rw [← List.prod_toFinset _ h₀.once]
    apply prod_nonneg
    intro p hm
    have h1 := h₀.prime p (List.mem_toFinset.mp hm)
    have h2 := (valid_frac h₀ p (List.mem_toFinset.mp hm)).2
    rw [← sub_nonneg] at h2
    have h3 : 0 < unitFactor p := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast h1.one_lt))
    apply nonneg_of_mul_nonneg_left _ h3
    rw [← model_eq h1 (hr p h1)]
    linarith
  have eq : mass (inclZero R) (remove s W) =
      density R (remove s W) * ∏ p ∈ U \ W.primeFactors, unitFactor p := by
    unfold mass density avoid
    rw [← List.prod_toFinset _ h₀.once,← List.prod_toFinset _ h₀.once,← he,← prod_mul_distrib]
    exact prod_congr rfl fun p hm => model_eq (h₀.prime p (List.mem_toFinset.mp hm))
      (hr p (h₀.prime p (List.mem_toFinset.mp hm)))
  rw [eq,← totient_prod W]
  rw [← prod_sdiff hsub] at hh
  convert mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg W) hp) using 1 <;> ring

end
end Multiplicity.Primes
