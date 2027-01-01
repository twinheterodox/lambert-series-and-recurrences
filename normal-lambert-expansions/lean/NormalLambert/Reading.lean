module
public import LargeBases.CRT

@[expose] public section
namespace NormalLambert
open LargeBases LargeBases.Congruence Finset
noncomputable section
open scoped Classical
variable {a d p H J j D t r l : ℕ}

/-- Outside this finite set of divisors, we can remove a prime factor
without disturbing the other offsets in the window. -/
def cap (H : ℕ) := Nat.factorial ((H+1)^2)

lemma large_factor (hd : 0 < d) (hne : ¬ d ∣ cap H) :
    ∃ a p, 0 < a ∧ p.Prime ∧ d = a*p ∧
      (H+1 < p ∨ H < p^a.factorization p) ∧
      ∀ c, c ∣ d → c ∣ cap H → c ∣ a := by
  have hcap : 0 < cap H := Nat.factorial_pos _
  have hex : ∃ p, (cap H).factorization p < d.factorization p := by
    by_contra! h
    exact hne ((Nat.factorization_le_iff_dvd hd.ne' hcap.ne').mp h)
  obtain ⟨p,hp⟩ := hex
  have pr : p.Prime := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_prime d hh] at hp
    omega
  have hp0 : p ∣ d := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hp
    omega
  obtain ⟨a,ha⟩ := hp0
  rw [mul_comm] at ha
  subst d
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hd)
  rw [Nat.factorization_mul ha.ne' pr.ne_zero, Finsupp.add_apply,pr.factorization_self] at hp
  refine ⟨a,p,ha,pr,rfl,?_,?_⟩
  · by_contra! h
    have hx : p^(a.factorization p + 1) ∣ cap H := by
      apply Nat.dvd_factorial (pow_pos pr.pos _)
      rw [pow_succ, sq]
      exact Nat.mul_le_mul (h.2.trans (Nat.le_succ _)) h.1
    exact hp.not_ge ((pr.pow_dvd_iff_le_factorization hcap.ne').mp hx)
  · intro c hc hc'
    have hc0 := (Nat.pos_of_dvd_of_pos hc hd).ne'
    apply (Nat.factorization_le_iff_dvd hc0 ha.ne').mp
    intro q
    by_cases he : p = q
    · subst q
      exact ((Nat.factorization_le_iff_dvd hc0 hcap.ne').mpr hc' p).trans (by omega)
    have h := (Nat.factorization_le_iff_dvd hc0 hd.ne').mpr hc q
    by_cases hq : q = 1
    · simp [hq]
    have hnd : ¬ q ∣ p := fun hq' => he (((Nat.dvd_prime pr).mp hq').resolve_left hq).symm
    rw [Nat.factorization_mul ha.ne' pr.ne_zero,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,add_zero] at h
    exact h

lemma common_power (hp : p.Prime) (ht : H < p^t) (hj : 0 < j)
    (hj' : j ≤ H) (hk : J ≤ H) (hne : j ≠ J)
    (hr : p^t ∣ r+J) (hl : p^t ∣ l+J) :
    Nat.gcd (r+j) (p^D) ∣ Nat.gcd (l+j) (p^D) := by
  have h1 := Nat.gcd_dvd_left (r+j) (p^D)
  have h2 := Nat.gcd_dvd_right (r+j) (p^D)
  obtain ⟨u,_,he⟩ := (Nat.dvd_prime_pow hp).mp h2
  have hu : u < t := by
    by_contra! h
    rw [he] at h1
    have hd := gap_dvd ((pow_dvd_pow p h).trans h1) hr
    have := Nat.le_of_dvd (gap_pos hne) hd
    unfold gap at this
    omega
  have heq : r ≡ l [MOD p^t] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl J)
    ((Nat.modEq_zero_iff_dvd.mpr hr).trans (Nat.modEq_zero_iff_dvd.mpr hl).symm)
  exact Nat.dvd_gcd (((heq.add_right j).dvd_iff (by rw [he]; exact pow_dvd_pow p hu.le)).mp h1) h2

lemma two_picks (hp : p.Prime) (ht : H+1 < p ∨ H < p^t) (hj : 0 < j)
    (hj' : j ≤ H) (hk : J ≤ H) (hne : j ≠ J) :
    Nat.gcd (residue p (t+1) J+j) (p^D) = Nat.gcd (residue p t J+j) (p^D) := by
  have h := spec hp (t+1) J
  have h' := spec hp t J
  rcases ht with ht|ht
  · rw [h.miss (by omega) hp hj hj' hk hne (by omega)]
    by_cases ht0 : t = 0
    · subst t
      exact (h'.skip hp hj hj' ht D).symm
    exact (h'.miss (by omega) hp hj hj' hk hne (by omega) D).symm
  have h1 := (pow_dvd_pow p (Nat.le_succ t)).trans h.hits
  exact Nat.dvd_antisymm (common_power hp ht hj hj' hk hne h1 h'.hits)
    (common_power hp ht hj hj' hk hne h'.hits h1)

structure Reading (s : Bool → ℕ) (W H J d a : ℕ) : Prop where
  grid : Grid s W H
  plus : part s W J true = d
  minus : part s W J false = a
  away : ∀ j, 0 < j → j ≤ H → j ≠ J → part s W j true = part s W j false

lemma reading (ha : 0 < a) (hp : p.Prime) (ht : H+1 < p ∨ H < p^a.factorization p)
    (hk : J ≤ H) : ∃ s W, Reading s W H J (a*p) a := by
  let U := (range (8*H+1)).filter Nat.Prime ∪ (a*p).primeFactors
  let E := 2*(a*p)+H+1
  have hpos := hp.pos
  have he : Space U E H (a*p) := by
    refine ⟨?_,subset_union_right,by unfold E; omega,by positivity⟩
    intro q hq
    rcases mem_union.mp hq with hq|hq
    · exact (mem_filter.mp hq).2
    · exact (Nat.mem_primeFactors.mp hq).1
  have sa := he.sub (dvd_mul_right a p)
  obtain ⟨n,_,h1⟩ := he.produce J 0
  obtain ⟨l,_,h2⟩ := sa.produce J 0
  let s (b : Bool) := if b then n else l
  have late {d m : ℕ} (sp : Space U E H d) (hm : Row U E m J d) (j) (h : H < j) :
      Nat.gcd (m+j) (modulus U E) ≤ scale j := by
    refine (sp.bound hm (by omega : 0 < j)).trans ?_
    have hle := Nat.le_of_dvd (gap_pos (by omega : j ≠ J)) (Nat.gcd_dvd_left (gap j J) d)
    rw [scale_eq,Nat.mul_comm (grain j)]
    have hi : gap j J ≤ j+2 := by unfold gap; omega
    exact Nat.mul_le_mul_right _ (hle.trans hi)
  refine ⟨s,modulus U E,⟨he.good,?_,?_,?_⟩,he.signal h1,sa.signal h2,?_⟩
  · intro q hq hle
    have hm : q ∈ U := mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩)
    exact (dvd_pow_self q he.power.ne').trans (dvd_prod_of_mem (fun q => q^E) hm)
  · rintro (_|_) j h h'
    · exact sa.free h2 h h'
    · exact he.free h1 h h'
  · rintro (_|_)
    · exact late sa h2
    · exact late he h1
  intro j hj hj' hne
  change Nat.gcd (n+j) (modulus U E) = Nat.gcd (l+j) (modulus U E)
  rw [he.split,he.split]
  apply prod_congr rfl
  intro q hq
  rw [((h1 q hq).add_right _).gcd_eq,((h2 q hq).add_right _).gcd_eq,
    Nat.factorization_mul ha.ne' hp.ne_zero,Finsupp.add_apply]
  by_cases h : p = q
  · subst q
    rw [hp.factorization_self]
    exact two_picks hp ht hj hj' hk hne
  have hh : ¬q ∣ p := fun hq' =>
    h (((Nat.prime_dvd_prime_iff_eq (he.prime _ hq) hp).mp hq').symm)
  rw [Nat.factorization_eq_zero_of_not_dvd hh,add_zero]

end
end NormalLambert
