module

public import RareRepeats.LambertVariation.Sample

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

/-- Counts against any progression avoiding the displayed coordinates. -/
def Dist (S : Finset ℕ) (f : Weight) (x B : ℝ) :=
  ∀ R M a : ℕ, 0 < M → (∀ p ∈ S, M.Coprime p) →
    |test R M a f - R/(M:ℝ)*x| ≤ B

/-- A certificate remains valid after multiplication by an independent test. -/
def Cert (S : Finset ℕ) (f : Weight) (x B : ℝ) :=
  ∀ ⦃T : Finset ℕ⦄ ⦃g : Weight⦄ ⦃y C : ℝ⦄, Disjoint S T → (∀ p ∈ T, Nat.Prime p) → 0 ≤ C → Dist T g y C →
    Dist (S ∪ T) (f*g) (x*y) (B*C)

variable {S T : Finset ℕ} {f g : Weight} {x y B C : ℝ}

theorem Dist.sub (hf : Dist S f x B) (hg : Dist S g y C) : Dist S (f-g) (x-y) (B+C) := by
  intro R M a hm hc
  have he : test R M a (f-g) = test R M a f - test R M a g := by
    simp only [test, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [he,mul_sub,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add (hf _ _ _ hm hc) (hg _ _ _ hm hc))

theorem Cert.zero (S : Finset ℕ) : Cert S 0 0 0 := by
  intro T g y C h ht hc hg R M a hm hh
  simp [test]

theorem Cert.one (S : Finset ℕ) : Cert S 1 1 1 := by
  intro T g y C h ht hc hg R M a hm hh
  rw [one_mul,one_mul,one_mul]
  exact hg _ _ _ hm fun p hp => hh _ (mem_union_right _ hp)

theorem Cert.weaken (hf : Cert S f x B) (h : S ⊆ T) (hb : B ≤ C) :
    Cert T f x C := by
  intro U g y D hd hu hD hg R M a hm hh
  exact (hf (Disjoint.mono_left h hd) hu hD hg _ _ _ hm fun p hp =>
    hh p (union_subset_union h (Subset.refl _) hp)).trans (mul_le_mul_of_nonneg_right hb hD)

theorem Cert.sub (hf : Cert S f x B) (hg : Cert S g y C) : Cert S (f-g) (x-y) (B+C) := by
  intro T w z D hd hu hD hw
  rw [sub_mul,sub_mul,add_mul]
  exact (hf hd hu hD hw).sub (hg hd hu hD hw)

theorem Cert.mul (hf : Cert S f x B) (hg : Cert T g y C) (h : Disjoint S T) (hc : 0 ≤ C) (htP : ∀ p ∈ T, Nat.Prime p) :
    Cert (S ∪ T) (f*g) (x*y) (B*C) := by
  intro U w z D hd hu hD hw
  obtain ⟨hl,hr⟩ := disjoint_union_left.mp hd
  rw [union_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact hf (disjoint_union_right.mpr ⟨h,hl⟩) (by
    intro p hp
    rcases mem_union.mp hp with ht|ht
    · exact htP _ ht
    · exact hu _ ht) (mul_nonneg hc hD) (hg hr hu hD hw)

theorem Cert.dist (hf : Cert S f x B) : Dist S f x B := by
  have h : Dist ∅ 1 1 1 := by
    intro R M a hm _
    rw [mul_one,abs_le]
    have ha := ap_bounds R a hm
    constructor <;> linarith
  simpa using hf (disjoint_empty_right _) (by simp) zero_le_one h

def hit (p : ℕ) (A : Finset ℕ) : Weight :=
  fun n => ∑ r ∈ A, mark (n ≡ r [MOD p])

theorem hit_eq {p : ℕ} {A : Finset ℕ} (h : A ⊆ range p) (n : ℕ) :
    hit p A n = mark (n%p ∈ A) := by
  unfold hit
  by_cases hn : n%p ∈ A
  · rw [sum_eq_single_of_mem (n%p) hn,mark_yes hn,mark_yes (Nat.mod_modEq n p).symm]
    intro r hr hne
    apply mark_no
    intro he
    exact hne ((Nat.mod_eq_of_lt (mem_range.mp (h hr))).symm.trans he.symm)
  · rw [mark_no hn]
    apply sum_eq_zero
    intro r hr
    apply mark_no
    intro he
    have he' : n%p = r := Eq.trans he (Nat.mod_eq_of_lt (mem_range.mp (h hr)))
    exact hn (he'.symm ▸ hr)

theorem Cert.hit {p : ℕ} (hp : p.Prime) (A : Finset ℕ) :
    Cert {p} (Sieve.hit p A) ((A.card:ℝ) / p) A.card := by
  intro T g y C hd ht hc hg R M a hm hh
  have hmp := hh p (by simp)
  have hmt : ∀ q ∈ T, (M*p).Coprime q := by
    intro q hq
    have h₁ := hh q (mem_union_right _ hq)
    have h₂ : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
      intro h
      have hq' : q ≠ p := fun e => disjoint_left.mp hd (mem_singleton.mpr e) hq
      exact hq' (((Nat.prime_dvd_prime_iff_eq hp (ht _ hq)).mp h).symm))
    exact Nat.coprime_mul_iff_left.mpr ⟨h₁,h₂⟩
  have he : test R M a (Sieve.hit p A*g) = ∑ r ∈ A, test R M a (mask p r g) := by
    simp only [test,Pi.mul_apply,Sieve.hit,mask,sum_mul,mul_sum]
    rw [sum_comm]
  rw [he, show (R:ℝ)/M*(A.card/p*y) = ∑ _r ∈ A, (R:ℝ)/(↑(M*p:ℕ))*y by
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul]; simp only [div_eq_mul_inv,mul_inv_rev];ring,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r _
  rw [test_mask a r hmp]
  exact hg _ _ _ (Nat.mul_pos hm hp.pos) hmt

end LambertVariation.Sieve
