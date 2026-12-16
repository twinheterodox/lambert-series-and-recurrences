module

public import PrimeWords.Layout
public import PrimeWords.Rough
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


open Screen
variable {ι : Type} [Fintype ι] {S : Finset ι}
    {u : ι → ℕ} {T : ι → Finset ℕ} {D a : ℕ}

def den (D a : ℕ) (u : ι → ℕ) (i : ι) := a + D.factorial*u i

theorem from_prod {κ : Type} {S : Finset κ} {f : κ → ℕ} {p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, p ∣ f i := by
  by_contra! h
  exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i hi =>
    hp.coprime_iff_not_dvd.mpr (h i hi)) hd

theorem step_mod (a b c : ℕ) : a+b*c ≡ a [MOD b] := by
  simp

omit [Fintype ι] in
theorem distinct_den (hu : Function.Injective u) (ub : ∀ i, u i < D)
    (ha : a ≡ 1 [MOD D.factorial]) {p : ℕ} (hp : p.Prime) {i j}
    (hi : p ∣ den D a u i) (hj : p ∣ den D a u j) : i = j := by
  have hn : ¬p ∣ D.factorial := fun h => hp.not_dvd_one
    ((((step_mod a _ (u i)).trans ha).dvd_iff h).mp hi)
  have hd := lt_of_not_ge (mt (Nat.Prime.dvd_factorial hp).mpr hn)
  have hh := (Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hj).symm
  have he := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hn)
    (hh.add_left_cancel' a)
  exact hu (he.eq_of_lt_of_lt ((ub _).trans hd) ((ub _).trans hd))

structure Packed (D a N : ℕ) (u : ι → ℕ) (T R : ι → Finset ℕ) : Prop where
  pos : 0 < a
  unit : a ≡ 1 [MOD D.factorial]
  apart : ∀ i j, i ≠ j → (den D a u i).Coprime (den D a u j)
  low : ∀ i, ∀ p ∈ T i, D < p ∧ p ≤ N
  high : ∀ i, ∀ p ∈ R i, N < p
  cap : ∀ i, #(R i) ≤ 20000 * Fintype.card ι
  primes : ∀ i, (den D a u i).primeFactors = T i ∪ R i

theorem pack [Nonempty ι] (hu : Function.Injective u) (ub : ∀ i, u i < D)
    (hd : 2 * Fintype.card ι ≤ D)
    (ht : ∀ i, ∀ p ∈ T i, D < p ∧ p.Prime)
    (dis : ∀ i j, ∀ p ∈ T i, p ∈ T j → i = j) :
    ∃ a N R, D ≤ N ∧ Packed D a N u T R := by
  classical
  let Q := fun i => ∏ p ∈ T i, p
  let W := D.factorial * ∏ i, Q i
  let N := D + univ.sup (fun i => (T i).sup id)
  have hi (i) : 0 < Q i := prod_pos fun p hp => (ht i p hp).2.pos
  have hw : 0 < W := Nat.mul_pos (Nat.factorial_pos _) (prod_pos fun i _ => hi i)
  have hq (p : ℕ) (hp : p.Prime) (i) : p ∣ Q i ↔ p ∈ T i := by
    have hv : (Q i).primeFactors = T i := Nat.primeFactors_prod (fun p h => (ht i p h).2)
    rw [← hv,Nat.mem_primeFactors]
    simp [hp,(hi i).ne']
  have hcop (i j) (hne : i ≠ j) : (Q i).Coprime (Q j) :=
    Nat.coprime_of_dvd' fun p hp he hh => (hne (dis i j p
      ((hq p hp i).mp he) ((hq p hp j).mp hh))).elim
  have hfac : D.factorial.Coprime (∏ i, Q i) := by
    apply Nat.Coprime.prod_right
    exact fun i _ => Nat.coprime_of_dvd' fun p hp he hh =>
      ((ht i p ((hq p hp i).mp hh)).1.not_ge ((hp.dvd_factorial).mp he)).elim
  obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset
    (fun i => neg (Q i) (D.factorial*u i)) Q univ (fun i _ => (hi i).ne')
    (fun i _ j _ h => hcop i j h)
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hfac 1 b
  let P := univ.image fun i => D.factorial*u i
  have hP : #P ≤ Fintype.card ι := card_image_le.trans (le_of_eq card_univ)
  obtain ⟨a,ha,he,H⟩ := rough_sample P Fintype.card_pos hP hw
    (fun p hp hl => dvd_mul_of_dvd_left (hp.dvd_factorial.mpr (hl.trans hd)) _) r N
  have one := (he.of_dvd (dvd_mul_right ..)).trans hr
  have reg (i) : Q i ∣ den D a u i := by
    apply (neg_eq (hi i)).mp
    have qd : Q i ∣ W := dvd_mul_of_dvd_right (dvd_prod_of_mem Q (mem_univ _)) _
    have hk := ((he.of_dvd qd).trans (hr'.of_dvd (dvd_prod_of_mem Q (mem_univ i)))).trans
      (hb i (mem_univ i))
    exact hk.trans (Nat.mod_eq_of_lt (neg_lt _ _ (hi i)))
  refine ⟨a,N,fun i => outside W (den D a u i),Nat.le_add_right ..,Nat.zero_lt_of_lt ha,one,
    fun i j hij => Nat.coprime_of_dvd' (fun p hp f g => (hij (distinct_den hu ub one hp f g)).elim),
    ?_,fun i => (H _ (mem_image_of_mem _ (mem_univ i))).2,
    fun i => (H _ (mem_image_of_mem _ (mem_univ i))).1,?_⟩
  · intro i p hp
    have ub' : p ≤ (T i).sup id := le_sup (f:=id) hp
    exact ⟨(ht i p hp).1,ub'.trans ((le_sup (f:=fun i => (T i).sup id) (mem_univ i)).trans
      (Nat.le_add_left _ _))⟩
  intro i
  ext p
  rw [mem_union]
  constructor
  · intro hh
    by_cases hW : p ∣ W
    · obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hh
      rcases pr.dvd_mul.mp hW with h|h
      · exact (pr.not_dvd_one ((((step_mod a _ (u i)).trans one).dvd_iff h).mp pd)).elim
      obtain ⟨j,_,hj⟩ := from_prod pr h
      obtain rfl := distinct_den hu ub one pr pd (hj.trans (reg j))
      exact Or.inl ((hq _ pr _).mp hj)
    exact Or.inr (mem_filter.mpr ⟨hh,hW⟩)
  rintro (hh|hh)
  · have pr := (ht i p hh).2
    exact Nat.mem_primeFactors.mpr ⟨pr,((hq _ pr _).mpr hh).trans (reg i),
      (Nat.add_pos_left (Nat.zero_lt_of_lt ha) _).ne'⟩
  exact (mem_filter.mp hh).1

end PrimeWords
