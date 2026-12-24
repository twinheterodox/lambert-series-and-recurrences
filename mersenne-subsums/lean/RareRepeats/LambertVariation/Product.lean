module

public import RareRepeats.LambertVariation.Abundance

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real Filter Sieve
open scoped Classical

theorem support_le (u : ℕ) : u.primeFactors.card ≤ u.divisors.card :=
  card_le_card fun _ hp => Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2

namespace Regime
variable {R : Regime} {f : ℕ → ℤ} {b a : ℕ}

theorem Rich.product {P Q S : ℕ → Prop} {t : ℕ}
    (hp : R.Rich P) (hq : R.Rich Q) (hd : ∀ u, P u → u.divisors.card ≤ t)
    (h : ∀ u v : ℕ, 1 < u → 1 < v → Disjoint u.primeFactors v.primeFactors →
      P u → Q v → S (u*v)) : R.Rich S := by
  intro k D
  filter_upwards [hp (2*k) D,hq (2*k) (D+t)] with i hi hj E hE
  obtain ⟨u,⟨⟨hu,he,hl⟩,hr⟩,hp⟩ := hi E hE
  obtain ⟨v,⟨⟨hv,he',hl'⟩,hr'⟩,hq⟩ := hj (E ∪ u.primeFactors)
    ((card_union_le _ _).trans (Nat.add_le_add hE ((support_le u).trans (hd u hp))))
  refine ⟨u*v,?_,h u v hu hv (he'.mono_right subset_union_right).symm hp hq⟩
  rw [ready,Suitable,Nat.primeFactors_mul (by omega) (by omega),Nat.cast_mul,
    log_mul (by positivity) (by positivity)]
  exact ⟨⟨one_lt_mul_of_lt_of_le hu hv.le,
    disjoint_union_left.mpr ⟨he,he'.mono_right subset_union_left⟩,
    fun p h => (mem_union.mp h).elim (hl p) (hl' p)⟩,R.add hr hr'⟩

structure Source (R : Regime) (f : ℕ → ℤ) where
  a : ℕ
  w : ℕ
  ha : 0 < a
  hw : 0 < w
  rich : R.Rich (fun v => v.divisors.card ≤ 2^w ∧ 0 < f (a*v))

theorem source (R : Regime) (A : Sequence b f) : Nonempty (Source R f) := by
  obtain ⟨a,w,ha,hw,h⟩ := R.abundance A
  exact ⟨⟨a,w,ha,hw,h⟩⟩

namespace Source
variable (S : Source R f) (A : Sequence b f)

include A in
theorem increment {u v : ℕ} (hu : 0 < u) (hv : 1 < v)
    (hd : Disjoint u.primeFactors v.primeFactors) (hf : 0 < f (S.a*v)) :
    contribution f (S.a*u) + 1 ≤ contribution f (S.a*(u*v)) := by
  have ha := S.ha
  have hx : S.a*v ∉ (S.a*u).divisors := by
    intro hx
    have h := Nat.dvd_of_mul_dvd_mul_left ha (Nat.mem_divisors.mp hx).1
    obtain ⟨p,hp,hv'⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
    exact disjoint_left.mp hd (hp.mem_primeFactors (hv'.trans h) hu.ne')
      (hp.mem_primeFactors hv' (by omega))
  have he : insert (S.a*v) (S.a*u).divisors ⊆ (S.a*(u*v)).divisors := by
    rw [insert_subset_iff]
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (dvd_mul_left _ _),by positivity⟩,
      Nat.divisors_subset_of_dvd (by positivity) (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _))⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f) he (fun d _ _ => A.nonneg d)
  rw [sum_insert hx] at hh
  unfold contribution
  omega

include A in
theorem linear (n : ℕ) :
    R.Rich (fun v => v.divisors.card ≤ 2^(S.w*(n+1)) ∧
      (n:ℤ) ≤ contribution f (S.a*v)) := by
  induction n with
  | zero =>
    refine S.rich.mono fun v _ h => ⟨by simpa using h.1,?_⟩
    exact_mod_cast A.count_nn _
  | succ n ih =>
    refine ih.product S.rich (t:=2^(S.w*(n+1))) (fun _ h => h.1) ?_
    intro u v hu hv hd hp hq
    refine ⟨(count_mul _ _).trans ?_,?_⟩
    · rw [Nat.mul_succ S.w (n+1),pow_add];exact Nat.mul_le_mul hp.1 hq.1
    · rw [Nat.cast_succ]
      exact le_trans (add_le_add_left hp.2 _) (S.increment A (by omega) hv hd hq.2)

end Source
end Regime
end LambertVariation
