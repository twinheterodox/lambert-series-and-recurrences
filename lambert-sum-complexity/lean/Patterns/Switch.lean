module
public import Patterns.Growth

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open scoped Classical
variable {f : ℕ → ℤ} {p d e : ℕ}

def thick (f : ℕ → ℤ) (H n : ℕ) : Prop :=
  0 < n ∧ f n ≠ 0 ∧ ∃ p ∈ n.primeFactors, H < p ^ (n.factorization p)

theorem has_thick (hi : (Function.support f).Infinite) (H : ℕ) : ∃ n, thick f H n := by
  obtain ⟨n,hn,hn'⟩ := hi.exists_gt (H^H)
  have hn0 : n ≠ 0 := by omega
  refine ⟨n,by omega,hn,?_⟩
  by_contra! h
  have hs : n.primeFactors ⊆ Icc 1 H := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hp'.pos,(Nat.le_of_dvd
      (pow_pos hp'.pos _) (Nat.dvd_ordProj_of_dvd hn0 hp' hd)).trans (h p hp)⟩
  have h1 : 0 < H := by
    by_contra! h0
    have hh : n.primeFactors = ∅ := eq_empty_of_forall_notMem fun i hi' => by
      have := mem_Icc.mp (hs hi')
      omega
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hh,prod_empty] at this
    simp [Nat.eq_zero_of_le_zero h0,← this] at hn'
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  apply hn'.not_ge
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization hn0)
    _ ≤ ∏ _ ∈ n.primeFactors, H := Finset.prod_le_prod h
    _ ≤ H^H := by rw [prod_const]; exact Nat.pow_le_pow_right h1 hc

theorem lower_valuation (hd : d ≠ 0) (hp : p.Prime) (hpd : p ∣ d)
    (he : e ∣ d) (he' : ¬e ∣ d/p) : e.factorization p = d.factorization p := by
  have he0 := ne_zero_of_dvd_ne_zero hd he
  have hdp : d / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos).ne'
  have h := (Nat.factorization_le_iff_dvd he0 hd).mpr he
  refine le_antisymm (h p) (le_of_not_gt fun hlt => he' ?_)
  rw [← Nat.factorization_le_iff_dvd he0 hdp,Nat.factorization_div hpd,hp.factorization]
  intro q
  rw [Finsupp.tsub_apply]
  by_cases hq : p = q
  · subst q
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hq),tsub_zero]
    exact h q

theorem switch_index (hi : (Function.support f).Infinite) (H : ℕ) :
    ∃ d p : ℕ, 0 < d ∧ f d ≠ 0 ∧ p.Prime ∧ p ∣ d ∧ H < p ^ (d.factorization p) ∧
      contribution f d - contribution f (d/p) = f d := by
  have hex := has_thick hi H
  let d := Nat.find hex
  obtain ⟨hd,hf,p,hp,hbig⟩ := (Nat.find_spec hex : thick f H d)
  obtain ⟨hp,hpd,hd0⟩ := Nat.mem_primeFactors.mp hp
  have hd' := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
  refine ⟨d,p,hd,hf,hp,hpd,hbig,?_⟩
  have hsub : (d/p).divisors ⊆ d.divisors.erase d := by
    intro i h
    obtain ⟨hi,h0⟩ := Nat.mem_divisors.mp h
    exact mem_erase.mpr ⟨((Nat.le_of_dvd hd' hi).trans_lt (Nat.div_lt_self hd hp.one_lt)).ne,
      Nat.mem_divisors.mpr ⟨hi.trans (Nat.div_dvd_of_dvd hpd),hd0⟩⟩
  have heq : contribution f (d/p) = ∑ i ∈ d.divisors.erase d, f i := by
    apply sum_subset hsub
    intro i hi hno
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hid := Nat.dvd_of_mem_divisors hi
    have hin : ¬i ∣ d/p := fun h => hno (Nat.mem_divisors.mpr ⟨h,hd'.ne'⟩)
    have he := lower_valuation hd0 hp hpd hid hin
    have hip : p ∣ i := (hp.dvd_iff_one_le_factorization (ne_zero_of_dvd_ne_zero hd0 hid)).mpr
      (he.symm ▸ (hp.dvd_iff_one_le_factorization hd0).mp hpd)
    by_contra hf'
    apply Nat.find_min hex (lt_of_le_of_ne (Nat.le_of_dvd hd hid) hne)
    exact ⟨Nat.pos_of_dvd_of_pos hid hd,hf',p,Nat.mem_primeFactors.mpr
      ⟨hp,hip,ne_zero_of_dvd_ne_zero hd0 hid⟩,by rw [he]; exact hbig⟩
  rw [heq,contribution,sub_eq_iff_eq_add,add_comm]
  exact (sum_erase_add _ f (Nat.mem_divisors.mpr ⟨dvd_refl d,hd0⟩)).symm

end Patterns
