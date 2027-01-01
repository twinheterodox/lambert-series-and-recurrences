module

public import LargeBases.Sampling

@[expose] public section
/- CRT lemmas adapted from Patterns.Shift and Patterns.Progressions,
   derived from C. M. Hong, Lean certificate, 26 December 2026,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
namespace E257.CRT
open scoped Classical
open Finset
variable {y W V g h d p D a e k n j : ℕ}

/-- One unused factor of each prime of the modulus. -/
def Spare (W g : ℕ) := ∀ p : ℕ, p.Prime → p ∣ W → g*p ∣ W

theorem Spare.coprime (hs : Spare W (Nat.gcd y W)) (hw : 0 < W) :
    Nat.Coprime (y / Nat.gcd y W) W := by
  apply Nat.coprime_of_dvd
  intro p hp hd hW
  have h := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right y hw)
  exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left hd)
    (Nat.dvd_div_of_mul_dvd (hs p hp hW))

theorem Spare.mul (ha : Spare W g) (hb : Spare V h) (hg : g ∣ W) (hh : h ∣ V) :
    Spare (W*V) (g*h) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h1|h2
  · rw [mul_right_comm]; exact Nat.mul_dvd_mul (ha p hp h1) hh
  · rw [mul_assoc]; exact Nat.mul_dvd_mul hg (hb p hp h2)

theorem Spare.square (d : ℕ) : Spare (d^2) d := by
  intro p hp hd
  rw [sq]
  exact Nat.mul_dvd_mul_left _ (hp.dvd_of_dvd_pow hd)

theorem Spare.one (W : ℕ) : Spare W 1 := by
  intro p _ hd; simpa using hd

theorem Spare.power (hg : g ∣ W^D) (h : g < 2^D) (hw : 0 < W) :
    Spare (W^D) g := by
  intro p hp hd
  apply (Nat.dvd_div_iff_mul_dvd hg).mp
  by_contra hno
  have hc := (hp.coprime_iff_not_dvd.mpr hno).pow_left D
  have hpw : p^D ∣ g * (W^D / g) := by
    rw [Nat.mul_div_cancel' hg]
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) D
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg (pow_pos hw D))
    (hc.dvd_of_dvd_mul_right hpw)
  exact h.not_ge ((Nat.pow_le_pow_left hp.two_le D).trans hle)

variable {ι : Type*} {f : ι → ℕ}
def Pair (f : ι → ℕ) := ∀ i j, i ≠ j → Nat.Coprime (f i) (f j)
theorem Pair.pow (h : Pair f) (n : ℕ) : Pair (fun i => f i^n) :=
  fun i j hij => ((h i j hij).pow_left n).pow_right n

theorem Pair.gcd_prod (h : Pair f) (y : ℕ) (s : Finset ι) :
    Nat.gcd y (∏ i ∈ s, f i) = ∏ i ∈ s, Nat.gcd y (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => h i j (by rintro rfl; contradiction)
    rw [prod_insert hi,prod_insert hi,hc.gcd_mul,ih]

theorem Pair.spare_prod (h : Pair f) (y : ℕ) (s : Finset ι)
    (hs : ∀ i, Spare (f i) (Nat.gcd y (f i))) :
    Spare (∏ i ∈ s, f i) (Nat.gcd y (∏ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,Nat.gcd_one_right]; exact Spare.one _
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => h i j (by rintro rfl; contradiction)
    rw [prod_insert hi,hc.gcd_mul]
    exact (hs i).mul ih (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
end E257.CRT

namespace LargeBases
open Finset E257 E257.Sieve E257.CRT
open scoped Classical
noncomputable section
namespace Congruence

variable {p e r J j D d H n : ℕ} {U : Finset ℕ}

structure Pick (p e J r : ℕ) : Prop where
  small : r < 2*p^e
  hits : p^e ∣ r+J
  exact : ¬ p^(e+1) ∣ r+J

theorem pick (hp : p.Prime) (e J : ℕ) : ∃ r, Pick p e J r := by
  let q := p^e
  let t := ((q-1)*J)%q
  have hq : 0 < q := pow_pos hp.pos _
  have ht : t < q := Nat.mod_lt _ hq
  have hd : q ∣ t+J := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((Nat.mod_modEq _ q).add_right _).trans
    rw [← Nat.succ_mul,show (q-1).succ = q by omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  by_cases h : p^(e+1) ∣ t+J
  · refine ⟨t+q,?_,?_,?_⟩
    · change _ < 2*q; omega
    · rw [Nat.add_right_comm]; exact dvd_add hd (dvd_refl q)
    · rw [Nat.add_right_comm,← Nat.dvd_add_iff_right h]
      exact fun hh => (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hh |>.not_gt
        (Nat.lt_succ_self _)
  · exact ⟨t,show t < 2*q by omega,hd,h⟩

def residue (p e J : ℕ) := if hp : p.Prime then Classical.choose (pick hp e J) else 0

theorem spec (hp : p.Prime) (e J) : Pick p e J (residue p e J) := by
  rw [residue,dite_eq_left hp]
  exact Classical.choose_spec (pick hp e J)

theorem Pick.center (h : Pick p e J r) (hp : p.Prime) (he : e ≤ D) :
    Nat.gcd (r+J) (p^D) = p^e := by
  have hd := Nat.gcd_dvd_left (r+J) (p^D)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (r+J) (p^D))
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd h.hits (pow_dvd_pow _ he))
  rw [hk] at hd ⊢
  exact pow_dvd_pow _ (le_of_not_gt fun hlt => h.exact ((pow_dvd_pow _ hlt).trans hd))

def gap (j J : ℕ) := (J-j)+(j-J)

theorem gap_pos (hne : j ≠ J) : 0 < gap j J := by unfold gap; omega
theorem gap_dvd (hj : n ∣ r+j) (hJ : n ∣ r+J) : n ∣ gap j J := by
  rw [gap,← Nat.add_sub_add_left r J j,← Nat.add_sub_add_left r j J]
  exact dvd_add (Nat.dvd_sub hJ hj) (Nat.dvd_sub hj hJ)

def excess (j p : ℕ) := if p ≤ Nat.sqrt (3*j)+2 then j+2 else 1
theorem excess_one (j p) : 1 ≤ excess j p := by unfold excess; split <;> omega

theorem Pick.off (h : Pick p e J r) (hp : p.Prime) (hj : 0 < j) (D : ℕ) :
    Nat.gcd (r+j) (p^D) ≤
    Nat.gcd (gap j J) (p^e) * Nat.gcd (j*(j+1)) (p^D) * excess j p := by
  have h1 : 0 < Nat.gcd (gap j J) (p^e) := Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _)
  have h2 : 0 < Nat.gcd (j*(j+1)) (p^D) := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hx := excess_one j p
  have hd := Nat.gcd_dvd_left (r+j) (p^D)
  have hl := Nat.gcd_dvd_right (r+j) (p^D)
  by_cases he : e = 0
  · have hr := h.small
    rw [he,pow_zero] at hr
    have hy : r+j ∣ j*(j+1) := by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
      · rw [zero_add]; exact dvd_mul_right _ _
      · rw [Nat.add_comm 1]; exact dvd_mul_left _ _
    exact (Nat.le_of_dvd h2 (Nat.dvd_gcd (hd.trans hy) hl)).trans
      ((Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_right _ hx))
  by_cases hs : Nat.gcd (r+j) (p^D) ∣ p^e
  · exact (Nat.le_of_dvd h1 (Nat.dvd_gcd (gap_dvd hd (hs.trans h.hits)) hs)).trans
      ((Nat.le_mul_of_pos_right _ h2).trans (Nat.le_mul_of_pos_right _ hx))
  obtain ⟨k,hk,hg⟩ := (Nat.dvd_prime_pow hp).mp hl
  have ht : e < k := by
    by_contra! hle
    exact hs (hg.symm ▸ pow_dvd_pow p hle)
  have hd' : p^(e+1) ∣ r+j := (pow_dvd_pow _ ht).trans (hg ▸ hd)
  have hd'' : p^e ∣ r+j := (pow_dvd_pow _ (Nat.le_succ _)).trans hd'
  rw [Nat.gcd_eq_right (gap_dvd hd'' h.hits)]
  have hu := Nat.le_of_dvd (by omega : 0 < r+j) hd'
  rw [pow_succ] at hu
  have hp' : p ≤ p^e := Nat.le_self_pow he _
  have hsmall := h.small
  have hb : p ≤ Nat.sqrt (3*j)+2 := by
    by_cases hb : p ≤ 2
    · omega
    have hc : (p-2)*(p-2) ≤ 3*j := by
      have hpp := Nat.mul_le_mul_left (p-2) hp'
      have hs : (p-2)*(p-2) ≤ (p-2)*p := Nat.mul_le_mul_left _ (by omega)
      refine (hs.trans hpp).trans ?_
      rw [Nat.sub_mul]
      rw [Nat.mul_comm (p^e) p] at hu
      omega
    have := Nat.le_sqrt.mpr hc
    omega
  rw [excess,ite_eq_left hb]
  refine (Nat.le_of_dvd (by omega : 0 < r+j) hd).trans ?_
  refine le_trans (b:=p^e*(j+2)) ?_ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h2))
  have hp0 := hp.pos
  nlinarith [Nat.mul_le_mul_right j (show 1 ≤ p^e by omega)]

def modulus (U : Finset ℕ) (D : ℕ) := ∏ p ∈ U, p^D

def Row (U : Finset ℕ) (D n J d : ℕ) :=
  ∀ p ∈ U, n ≡ residue p (d.factorization p) J [MOD p^D]

structure Space (U : Finset ℕ) (D H d : ℕ) : Prop where
  prime : ∀ p ∈ U, Nat.Prime p
  contains : d.primeFactors ⊆ U
  room : 2*d + H < D
  pos : 0 < d

namespace Space
variable (s : Space U D H d)
include s

theorem good : 0 < modulus U D := prod_pos fun _ h => pow_pos (s.prime _ h).pos _
theorem power : 0 < D := by have := s.room; omega

theorem val_le (hp : p ∈ U) : d.factorization p ≤ D := by
  have h0 : d < D := by have := s.room; omega
  exact Nat.factorization_le_of_le_pow
    (((h0.trans Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (s.prime _ hp).two_le D)).le)

theorem sub {a : ℕ} (ha : a ∣ d) : Space U D H a :=
  ⟨s.prime,(Nat.primeFactors_mono ha s.pos.ne').trans s.contains,by
    have := Nat.le_of_dvd s.pos ha
    have := s.room
    omega,Nat.pos_of_dvd_of_pos ha s.pos⟩

theorem pair : Pair (fun p : U => p.val^D) := by
  refine Pair.pow (f:=fun p : U => p.val) ?_ D
  exact fun p q h => (Nat.coprime_primes (s.prime _ p.property) (s.prime _ q.property)).mpr
    (fun he => h (Subtype.ext he))

theorem split (x : ℕ) :
    Nat.gcd x (modulus U D) = ∏ p ∈ U, Nat.gcd x (p^D) := by
  unfold modulus
  rw [← prod_attach U (fun p => p^D),← prod_attach U (fun p => Nat.gcd x (p^D))]
  exact s.pair.gcd_prod x U.attach

theorem produce (J N : ℕ) : ∃ n, N ≤ n ∧ Row U D n J d := by
  let r (p : U) := residue p.val (d.factorization p.val) J
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset r (fun p : U => (p:ℕ)^D)
    univ (fun i _ => (pow_pos (s.prime _ i.property).pos D).ne') (fun i _ j _ => s.pair i j)
  refine ⟨m + modulus U D*N,(Nat.le_mul_of_pos_left N s.good).trans (by omega),fun p hp => ?_⟩
  have hd := (dvd_prod_of_mem (fun q => q^D) hp).trans (dvd_mul_right (modulus U D) N)
  exact ((Nat.modEq_zero_iff_dvd.mpr hd).add_left m).trans (by
    rw [Nat.add_zero]
    exact hm ⟨p,hp⟩ (mem_univ _))

theorem recover : d = ∏ p ∈ U, p ^ d.factorization p := by
  refine (Nat.prod_primeFactors_pow_factorization s.pos.ne').trans (prod_subset s.contains ?_)
  intro p hp hno
  rw [Nat.factorization_eq_zero_of_not_dvd (fun h =>
    hno (Nat.mem_primeFactors.mpr ⟨s.prime _ hp,h,s.pos.ne'⟩)),pow_zero]

theorem signal (hn : Row U D n J d) : Nat.gcd (n+J) (modulus U D) = d := by
  rw [s.split]
  refine Eq.trans ?_ s.recover.symm
  apply prod_congr rfl
  intro p hp
  rw [((hn p hp).add_right J).gcd_eq]
  exact (spec (s.prime _ hp) _ _).center (s.prime _ hp) (s.val_le hp)

theorem spare (hn : Row U D n J d) (hj0 : 0 < j) (hj : j ≤ H) :
    Spare (modulus U D) (Nat.gcd (n+j) (modulus U D)) := by
  have h : ∀ p : U, Spare ((p:ℕ)^D) (Nat.gcd (n+j) ((p:ℕ)^D)) := by
    intro p
    have hp := s.prime p p.property
    refine Spare.power (Nat.gcd_dvd_right _ _) ?_ hp.pos
    rw [((hn p p.property).add_right j).gcd_eq]
    have h1 := (spec hp (d.factorization p) J).small
    have h2 := Nat.le_of_dvd s.pos (Nat.ordProj_dvd d p)
    apply (Nat.le_of_dvd (by omega : 0 < residue p (d.factorization p) J + j)
        (Nat.gcd_dvd_left _ _)).trans_lt
    exact lt_trans (lt_of_le_of_lt (by omega) s.room) Nat.lt_two_pow_self
  unfold modulus
  rw [← prod_attach U (fun p => p^D)]
  exact s.pair.spare_prod (n+j) U.attach h

theorem free (hn : Row U D n J d) (hj0 : 0 < j) (hj : j ≤ H) (x : ℕ) :
    Nat.Coprime (quotient (n+j) (modulus U D) x) (modulus U D) := by
  have hs := s.spare hn hj0 hj
  have he : Nat.gcd (val (n+j) (modulus U D) x) (modulus U D) =
      Nat.gcd (n+j) (modulus U D) := Nat.gcd_add_mul_left_left _ _ _
  rw [quotient,← he]
  rw [← he] at hs
  exact hs.coprime s.good

theorem split_d (x : ℕ) :
    Nat.gcd x d = ∏ p ∈ U, Nat.gcd x (p ^ d.factorization p) := by
  have h : Pair (fun p : U => p.val^(d.factorization p.val)) :=
    fun p q h => (((Nat.coprime_primes (s.prime _ p.property) (s.prime _ q.property)).mpr
      (fun he => h (Subtype.ext he))).pow_left _).pow_right _
  conv_lhs => rw [s.recover]
  rw [← prod_attach U (fun p => p^d.factorization p),
    ← prod_attach U (fun p => Nat.gcd x (p^d.factorization p))]
  exact h.gcd_prod x U.attach

theorem bound (hn : Row U D n J d) (hj : 0 < j) :
    Nat.gcd (n+j) (modulus U D) ≤ Nat.gcd (gap j J) d * grain j := by
  have he : ∏ p ∈ U, excess j p ≤ (j+2)^(Nat.sqrt (3*j)+3) := by
    unfold excess
    rw [← prod_filter,prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have hs : U.filter (fun p => p ≤ Nat.sqrt (3*j)+2) ⊆ range (Nat.sqrt (3*j)+3) :=
      fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
    exact (card_le_card hs).trans_eq (card_range _)
  rw [s.split]
  refine (prod_le_prod (s:=U) (fun p hp => ?_) : _ ≤ ∏ p ∈ U,
    Nat.gcd (gap j J) (p^d.factorization p) * Nat.gcd (j*(j+1)) (p^D) * excess j p).trans ?_
  · rw [((hn p hp).add_right _).gcd_eq]
    exact (spec (s.prime _ hp) _ _).off (s.prime _ hp) hj D
  · rw [prod_mul_distrib,prod_mul_distrib,← s.split,← s.split_d, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ _)) he).trans ?_
    rw [grain,show Nat.sqrt (3*j)+5 = 2+(Nat.sqrt (3*j)+3) by omega,pow_add _ 2]
    exact Nat.mul_le_mul_right _ (show j*(j+1) ≤ (j+2)^2 by nlinarith)
end Space

theorem congruent {a b : ℕ} (hd : 0 < d)
    (h : ∀ p ∈ d.primeFactors, a ≡ b [MOD p^d.factorization p]) : a ≡ b [MOD d] := by
  have aux (V : Finset ℕ) (hv : V ⊆ d.primeFactors) :
      a ≡ b [MOD ∏ p ∈ V, p^d.factorization p] := by
    induction V using Finset.induction_on with
    | empty => simp [Nat.ModEq,Nat.mod_one]
    | @insert p V hp ih =>
      have hsub : V ⊆ d.primeFactors := (subset_insert _ _).trans hv
      have hmem := hv (mem_insert_self p V)
      rw [prod_insert hp]
      apply (Nat.modEq_and_modEq_iff_modEq_mul ?_).mp ⟨h p hmem,ih hsub⟩
      apply Nat.Coprime.prod_right
      intro q hq
      exact (((Nat.coprime_primes (Nat.mem_primeFactors.mp hmem).1
        (Nat.mem_primeFactors.mp (hsub hq)).1).mpr
          (fun he => hp (he.symm ▸ hq))).pow_left _).pow_right _
  have he := aux d.primeFactors (by rfl)
  rwa [← Nat.prod_primeFactors_pow_factorization hd.ne'] at he

theorem Pick.miss (h : Pick p e J r) (he : 0 < e) (hp : p.Prime)
    (hj : 0 < j) (hl : j ≤ H) (hk : J ≤ H) (hne : j ≠ J) (hb : H < p) (D : ℕ) :
    Nat.gcd (r+j) (p^D) = 1 := by
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hd' := gap_dvd hd ((dvd_pow_self p he.ne').trans h.hits)
  have := Nat.le_of_dvd (gap_pos hne) hd'
  unfold gap at this
  omega

theorem Pick.skip (h : Pick p 0 J r) (hp : p.Prime)
    (hj : 0 < j) (hl : j ≤ H) (hb : H+1 < p) (D : ℕ) :
    Nat.gcd (r+j) (p^D) = 1 := by
  have hs := h.small
  rw [pow_zero] at hs
  exact ((hp.coprime_iff_not_dvd.mpr fun hd : p ∣ r+j =>
    (by have := Nat.le_of_dvd (by omega : 0 < r+j) hd; omega)).symm.pow_right D).gcd_eq_one

theorem Space.agree {a v l : ℕ} (s : Space U D H (a*v)) (hv : 0 < v)
    (hr : rough ((8*H+a:ℕ):ℝ) v) (hn : Row U D n J (a*v)) (hl : Row U D l J a)
    (_hh : 0 < H) (hk : J ≤ H) (hj : 0 < j) (hj' : j ≤ H) (hne : j ≠ J) :
    Nat.gcd (n+j) (modulus U D) = Nat.gcd (l+j) (modulus U D) := by
  have ha := (s.sub (dvd_mul_right _ _)).pos
  rw [s.split,s.split]
  apply prod_congr rfl
  intro p hp
  have h := s.prime _ hp
  rw [((hn p hp).add_right _).gcd_eq,((hl p hp).add_right _).gcd_eq,
    Nat.factorization_mul ha.ne' hv.ne',Finsupp.add_apply]
  by_cases hd : p ∣ v
  · have hb : 8*H+a < p := by exact_mod_cast hr _ h hd
    have ha' := Nat.factorization_eq_zero_of_not_dvd
      (show ¬ p ∣ a from fun hd => (by have := Nat.le_of_dvd ha hd; omega))
    have he : 0 < v.factorization p := h.factorization_pos_of_dvd hv.ne' hd
    rw [ha',zero_add,(spec h _ _).miss he h hj hj' hk hne (by omega),
      (spec h _ _).skip h hj hj' (by omega)]
  · rw [Nat.factorization_eq_zero_of_not_dvd hd,add_zero]

end Congruence
open Congruence

structure Match (s : Bool → ℕ) (W H J N D a v : ℕ) : Prop where
  grid : Grid s W H
  high : ∀ b, N ≤ s b
  eq : s true ≡ s false [MOD D]
  first : part s W J true = a*v
  second : part s W J false = a
  same : ∀ j, 0 < j → j ≤ H → j ≠ J → part s W j true = part s W j false
  small : ∀ j, 0 < j → j ≤ H → j ≠ J → part s W j false ≤ a*scale j ∧
    part s W j false ≤ H*scale j

theorem make_match {a v J H D : ℕ} (ha : 0 < a) (hv : 0 < v)
    (hj : 0 < J) (hk : J ≤ H) (hd : 0 < D)
    (hr : rough ((8*H+a+D:ℕ):ℝ) v) (N : ℕ) :
    ∃ s W, Match s W H J N D a v := by
  let U := ((range (8*H+1)).filter Nat.Prime ∪ (a*v).primeFactors) ∪ D.primeFactors
  let E := 2*(a*v*D)+H+1
  have he : Space U E H (a*v*D) := by
    refine ⟨?_,?_,by unfold E; omega,by positivity⟩
    · intro p hp
      rcases mem_union.mp hp with hp|hp
      · rcases mem_union.mp hp with hp|hp
        · exact (mem_filter.mp hp).2
        · exact (Nat.mem_primeFactors.mp hp).1
      · exact (Nat.mem_primeFactors.mp hp).1
    · intro p hp
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      rcases hpr.dvd_mul.mp hpd with hp|hp
      · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr
          ⟨hpr,hp,by positivity⟩))
      · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hp,hd.ne'⟩)
  have sv := he.sub (dvd_mul_right (a*v) D)
  have sa := sv.sub (dvd_mul_right a v)
  have sd := he.sub (dvd_mul_left D (a*v))
  obtain ⟨n,hn,h1⟩ := sv.produce J N
  obtain ⟨l,hl,h2⟩ := sa.produce J N
  let s (b : Bool) := if b then n else l
  have late {d m : ℕ} (sp : Space U E H d) (hm : Row U E m J d) (j) (h : H < j) :
      Nat.gcd (m+j) (modulus U E) ≤ scale j := by
    refine (sp.bound hm (by omega : 0 < j)).trans ?_
    have hle := Nat.le_of_dvd (gap_pos (by omega : j ≠ J)) (Nat.gcd_dvd_left (gap j J) d)
    rw [scale_eq,Nat.mul_comm (grain j)]
    have hi : gap j J ≤ j+2 := by unfold gap; omega
    exact Nat.mul_le_mul_right _ (hle.trans hi)
  refine ⟨s,modulus U E,⟨he.good,?_,?_,?_⟩,?_,?_,sv.signal h1,sa.signal h2,?_,?_⟩
  · intro p hp hle
    have hm : p ∈ U := mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
    exact (dvd_pow_self p he.power.ne').trans (dvd_prod_of_mem (fun p => p^E) hm)
  · rintro (_|_) j h h'
    · exact sa.free h2 h h'
    · exact sv.free h1 h h'
  · rintro (_|_)
    · exact late sa h2
    · exact late sv h1
  · rintro (_|_)
    · exact hl
    · exact hn
  · apply congruent hd
    intro p hp
    have hm := sd.contains hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hv' : ¬ p ∣ v := by
      intro h
      have : 8*H+a+D < p := by exact_mod_cast hr p hpr h
      have := Nat.le_of_dvd hd hpd
      omega
    have hh := h1 p hm
    rw [Nat.factorization_mul ha.ne' hv.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hv',add_zero] at hh
    exact (hh.trans (h2 p hm).symm).of_dvd (pow_dvd_pow _ (sd.val_le hm))
  · exact fun _ h h' hne => sv.agree hv (fun p hp hd => lt_of_le_of_lt
      (Nat.cast_le.mpr (Nat.le_add_right _ D)) (hr _ hp hd)) h1 h2
      (hj.trans_le hk) hk h h' hne
  · intro j h h' hne
    have hb := sa.bound h2 h
    have hl := Nat.le_of_dvd (gap_pos hne) (Nat.gcd_dvd_left (gap j J) a)
    have hi : gap j J ≤ H := by unfold gap; omega
    exact ⟨hb.trans (Nat.mul_le_mul (Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)) (grain_le _)),
      hb.trans (Nat.mul_le_mul (hl.trans hi) (grain_le _))⟩
end
end LargeBases
