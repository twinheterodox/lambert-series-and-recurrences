module
public import Patterns.LocalBounds

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
open E257.CRT E257
open scoped Classical

variable {U : Finset ℕ} {D d k n n' R t p j : ℕ}

def modulus (U : Finset ℕ) (D : ℕ) := ∏ p ∈ U, p^D

def Row (U : Finset ℕ) (D n k d : ℕ) :=
  ∀ p ∈ U, Fits p D n k (d.factorization p)

structure Space (U : Finset ℕ) (D R d : ℕ) : Prop where
  prime : ∀ p ∈ U, Nat.Prime p
  contains : d.primeFactors ⊆ U
  room : d + (d+2)*(R+R) < D
  pos : d ≠ 0

namespace Space
variable (s : Space U D R d)
include s

theorem good : 0 < modulus U D := prod_pos fun _ h => pow_pos (s.prime _ h).pos _

theorem power : 0 < D := by have := s.room; omega

theorem val_le (hp : p ∈ U) : d.factorization p ≤ D := by
  have h0 : d < D := lt_of_le_of_lt (Nat.le_add_right _ _) s.room
  exact Nat.factorization_le_of_le_pow
    (((h0.trans Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (s.prime _ hp).two_le D)).le)

theorem sub {a : ℕ} (ha : a ∣ d) : Space U D R a :=
  ⟨s.prime,(Nat.primeFactors_mono ha s.pos).trans s.contains,by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero s.pos) ha
    nlinarith [s.room],ne_zero_of_dvd_ne_zero s.pos ha⟩

theorem pair : Pair (fun p : U => p.val^D) := by
  refine Pair.pow (f:=fun p : U => p.val) ?_ D
  exact fun p q h => (Nat.coprime_primes (s.prime _ p.property) (s.prime _ q.property)).mpr
    (fun he => h (Subtype.ext he))

theorem split (x : ℕ) :
    Nat.gcd x (modulus U D) = ∏ p ∈ U, Nat.gcd x (p^D) := by
  unfold modulus
  rw [← prod_attach U (fun p => p^D),← prod_attach U (fun p => Nat.gcd x (p^D))]
  exact s.pair.gcd_prod x U.attach

theorem produce (k : ℕ) : ∃ n, Row U D n k d := by
  choose r hr using fun p : U => solve (pow_pos (s.prime _ p.property).pos D)
    ((den_spec (s.prime _ p.property) (d.factorization p)).1.pow_left D)
    ((p:ℕ)^d.factorization p) k
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset r (fun p : U => (p:ℕ)^D)
    univ (fun i _ => (pow_pos (s.prime _ i.property).pos D).ne') (fun i _ j _ => s.pair i j)
  exact ⟨m,fun p hp => (((hm ⟨p,hp⟩ (mem_univ _)).add_right _).mul_left _).trans (hr _)⟩

theorem signal (hn : Row U D n k d) : Nat.gcd (n+k) (modulus U D) = d := by
  rw [s.split]
  have e : d = ∏ p ∈ U, p ^ d.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization s.pos).trans (prod_subset s.contains ?_)
    intro p hp hno
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h =>
      hno (Nat.mem_primeFactors.mpr ⟨s.prime _ hp,h,s.pos⟩)),pow_zero]
  exact (prod_congr rfl fun p hp => (hn p hp).center (s.prime _ hp) (s.val_le hp)).trans e.symm

theorem spare (hn : Row U D n k d) (hk : k ≤ R) (hj : j ≤ R) :
    Spare (modulus U D) (Nat.gcd (n+j) (modulus U D)) := by
  have h : ∀ p : U, Spare ((p:ℕ)^D) (Nat.gcd (n+j) ((p:ℕ)^D)) := by
    intro p
    have hp := s.prime p p.property
    refine Spare.power (Nat.gcd_dvd_right _ _) ?_ hp.pos
    have he := den_spec hp (d.factorization p)
    have h1 := gcd_control (pow_pos hp.pos _) he.2.1 (hn _ p.property) j
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero s.pos) (Nat.ordProj_dvd d p)
    refine h1.trans_lt (lt_trans (lt_of_le_of_lt ?_ s.room) Nat.lt_two_pow_self)
    exact Nat.add_le_add h2 (Nat.mul_le_mul (le_trans he.2.2 (by omega)) (by omega))
  unfold modulus
  rw [← prod_attach U (fun p => p^D)]
  exact s.pair.spare_prod (n+j) U.attach h

theorem off (hn : Row U D n k d) (hp : p.Prime) (hd : p ∣ d)
    (hn' : Row U D n' k (d/p)) (hj : j ≤ R) (hk : k ≤ R) (hne : j ≠ k)
    (hbig : (4*R+3)^2 < p^d.factorization p) :
    Nat.gcd (n+j) (modulus U D) = Nat.gcd (n'+j) (modulus U D) := by
  rw [s.split,s.split]
  refine prod_congr rfl fun q hq => ?_
  have hu := hn' q hq
  rw [Nat.factorization_div hd,hp.factorization,Finsupp.tsub_apply] at hu
  by_cases h : q = p
  · subst q
    rw [Finsupp.single_eq_same] at hu
    exact (hn _ hq).compare hu hp (s.val_le hq) hj hk hne hbig
  · rw [Finsupp.single_eq_of_ne h,tsub_zero] at hu
    exact (hn _ hq).unique hu (s.prime _ hq) _

theorem late (hn : Row U D n k d) (ht : 0 < t) :
    Nat.gcd (n+(k+t)) (modulus U D) ≤ ((t+2)^2)^Ω (obstacle t) := by
  rw [s.split]
  let T := U.filter fun p => Nat.gcd (n+(k+t)) (p^D) ≠ 1
  have hsub : T ⊆ (obstacle t).primeFactors := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨s.prime _ hp,
      ((hn p hp).late (s.prime _ hp) ht).2 he,by unfold obstacle; positivity⟩
  have heq := prod_subset (filter_subset (fun p => Nat.gcd (n+(k+t)) (p^D) ≠ 1) U)
    (f:=fun p => Nat.gcd (n+(k+t)) (p^D)) (by
      intro p hp hno
      exact of_not_not (fun h => hno (mem_filter.mpr ⟨hp,h⟩)))
  rw [← heq]
  refine le_trans (b:=∏ _ ∈ T, (t+2)^2) (Finset.prod_le_prod ?_) ?_
  · intro p hp
    have h := (mem_filter.mp hp).1
    exact ((hn _ h).late (s.prime _ h) ht).1
  · rw [prod_const]
    exact Nat.pow_le_pow_right (by positivity)
      ((card_le_card hsub).trans (List.toFinset_card_le _))
end Space

theorem Row.move (hn : Row U D n k d) (h : n' ≡ n [MOD modulus U D]) : Row U D n' k d :=
  fun _ hp => (((h.of_dvd (dvd_prod_of_mem (fun p => p^D) hp)).add_right _).mul_left _).trans (hn _ hp)

end Switch

end Patterns
