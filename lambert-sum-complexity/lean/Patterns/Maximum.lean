module
public import Patterns.Iterate

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}

def count (A : Set ℕ) (n : ℕ) := (n.divisors.filter (· ∈ A)).card

theorem count_cast (A : Set ℕ) (n : ℕ) : (count A n:ℤ) = F A n := by simp [F,wt,count]

theorem count_mono {n m : ℕ} (hd : n ∣ m) (hm : 0 < m) : count A n ≤ count A m :=
  card_le_card (filter_subset_filter _ fun _ h => Nat.mem_divisors.mpr
    ⟨(Nat.dvd_of_mem_divisors h).trans hd,hm.ne'⟩)

def Legal (Z t D : ℕ) := 0 < D ∧ Ω D ≤ t ∧ ∀ p : ℕ, p.Prime → p ∣ D → Z < p

def Peak (A : Set ℕ) (a t v : ℕ) := ∀ Z, ∃ D, Legal Z t D ∧ v ≤ count A (a*D)

def height (A : Set ℕ) (a t : ℕ) := Nat.findGreatest (Peak A a t) (a*2^t)

theorem attained (A : Set ℕ) (a t : ℕ) : Peak A a t (height A a t) := by
  apply Nat.findGreatest_spec (Nat.zero_le _)
  intro Z
  exact ⟨1,⟨by decide,by simp,fun p hp hd => (hp.not_dvd_one hd).elim⟩,Nat.zero_le _⟩

theorem height_bound (A : Set ℕ) (a t : ℕ) : height A a t ≤ a*2^t := Nat.findGreatest_le _

theorem greatest (h : Peak A a t n) : n ≤ height A a t := by
  refine Nat.le_findGreatest ?_ h
  obtain ⟨D,⟨hp,hD,_⟩,hn⟩ := h 0
  have h1 : (n:ℝ) ≤ tau (a*D) := Nat.cast_le.mpr (hn.trans (card_filter_le _ _))
  have h2 := (tau_pow hp).trans (pow_le_pow_right₀ (by norm_num) hD)
  exact_mod_cast (h1.trans ((tau_mul _ _).trans
    (mul_le_mul (tau_le_self _) h2 (by unfold tau; positivity) (by positivity))))

theorem stabilizes (A : Set ℕ) (a t : ℕ) :
    ∃ Z, ∀ D, Legal Z t D → count A (a*D) ≤ height A a t := by
  by_contra! h
  have he : Peak A a t (height A a t + 1) := h
  exact (Nat.lt_succ_self _).not_ge (greatest he)

lemma omega_sf (h : Squarefree n) : Ω n = n.primeFactors.card :=
  (List.toFinset_card_of_nodup h.nodup_primeFactorsList).symm

lemma combine {E : Finset ℕ} {R t₀ : ℕ} {η x : ℝ}
    (hE : ∀ e ∈ E, Piece A ∅ R t₀ η x a e) (ha : 0 < a)
    (hz : (Z:ℝ) ≤ exp (η*x)) :
    ∃ D, Legal Z (E.card*t₀) D ∧ E.card ≤ count A (a*D) := by
  let D := ∏ e ∈ E, e
  have hp (e) (he : e ∈ E) : 0 < e := (hE e he).large.bot_lt
  have hd : 0 < D := prod_pos hp
  refine ⟨D,⟨hd,?_,?_⟩,?_⟩
  · have hb : ∀ F ⊆ E, Ω (∏ e ∈ F, e) ≤ F.card*t₀ := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert i U hi ih =>
        intro hs
        obtain ⟨he,hu⟩ := insert_subset_iff.mp hs
        rw [card_insert_of_notMem hi,add_mul,one_mul,prod_insert hi,
          Ω_mul (hp i he) (prod_pos fun e h => hp e (hu h)),omega_sf (hE i he).squarefree,add_comm]
        exact Nat.add_le_add (ih hu) (hE i he).size
    exact hb E Subset.rfl
  · intro p hpr hpd
    obtain ⟨e,he,hpe⟩ := (hpr.prime.dvd_finsetProd_iff (fun e : ℕ => e)).mp hpd
    exact Nat.cast_lt.mp (hz.trans_lt ((hE e he).rough p hpr hpe))
  · apply card_le_card_of_injOn (fun e => a*e)
    · exact fun e he => mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left _ (dvd_prod_of_mem (fun e : ℕ => e) he),(Nat.mul_pos ha hd).ne'⟩,
        (hE e he).selected⟩
    exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he

end Signal

end Patterns
