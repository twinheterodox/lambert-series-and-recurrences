module

public import PrimeWords.Sparse

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace ArrayData
open Screen

variable {s K H : ℕ} (A : ArrayData s K H)

def ceilingPrime (P : ℕ) := A.floorPrime + P

structure Safe (f : ℕ → ℤ) (R C r P Y L : ℕ) (m : Fin s → ℕ) : Prop where
  trial : A.Trial R r P Y L m
  placed : A.Place P
  sparse : Sparse f R C
  first : Protect f (2*s*H) A.D
  second : ∀ p ∈ P.primeFactors, ∀ e, f e ≠ 0 → p ∈ e.primeFactors →
    ∀ q ∈ e.primeFactors, A.floorPrime < q
  cap : A.ceilingPrime P ≤ Y
  third : Protect f (A.ceilingPrime P) Y
  wide : 2*s*H ≤ A.D

variable {A} {R C r P P' Y Y' L k e : ℕ} {m m' : Fin s → ℕ} {f : ℕ → ℤ}

theorem Safe.ymax (h : A.Safe f R C r P Y L m) : A.floorPrime ≤ Y :=
  (Nat.le_add_right _ _).trans h.cap

theorem Safe.high_stock (h : A.Safe f R C r P Y L m) (he : f e ≠ 0)
    (touches : touch A.stock e) {i : Fin s} (hk : 0 < k) (hu : k ≤ H)
    (hd : e ∣ m i+k) : e ∣ A.root^R := by
  obtain ⟨p,hmem,hp⟩ := touches
  have hl := h.first.above he hmem (A.mem_stock hp).2
  have he' := h.third e he p hmem ((A.below p hp).trans (Nat.le_add_right ..))
  apply h.sparse.power he
  intro q hq
  obtain ⟨pr,qd,hn⟩ := Nat.mem_primeFactors.mp hq
  apply (A.root_iff pr).mpr
  by_contra hs
  by_cases hm : q ∈ P.primeFactors
  · exact (h.second _ hm _ he hq _ hmem).not_ge (A.below _ hp)
  have no := mt (A.base_iff h.placed R pr).mp (not_or.mpr ⟨hs,hm⟩)
  have ha := h.trial.avoid k hk hu i q
    (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,qd.trans hd,by omega⟩,no⟩)
  exact (ha.resolve_left (hl q hq).not_ge).not_ge
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) qd).trans he')

theorem Safe.fixed (h : A.Safe f R C r P Y L m) (g : A.Safe f R C r P' Y' L m')
    (hk : 0 < k) (hu : k ≤ H) (i : Fin s) :
    contribution (inside A.stock f) (m i+k) = contribution (inside A.stock f) (m' i+k) := by
  refine contribution_congr (by omega) (by omega) fun e he => ?_
  have hn : touch A.stock e ∧ f e ≠ 0 := by
    unfold inside at he
    split at he
    · exact ⟨by assumption,he⟩
    contradiction
  have ht := h.trial.compare g.trial k i
  exact ⟨fun hd => (ht.dvd_iff (h.high_stock hn.2 hn.1 hk hu hd)).mp hd,
    fun hd => (ht.dvd_iff (g.high_stock hn.2 hn.1 hk hu hd)).mpr hd⟩

theorem Safe.rest (h : A.Safe f R C r P Y L m) (hk : 0 < k)
    (i j : Fin s) (he : A.r.proj k i = A.r.proj k j) :
    contribution (away A.stock f) (m i+k) = contribution (away A.stock f) (m j+k) := by
  refine contribution_congr (by omega) (by omega) fun e hn => ?_
  unfold away at hn
  split at hn
  · contradiction
  next hno =>
    have hv := (h.sparse.composite e hn).1
    apply h.trial.eq_dvd he
    exact Nat.coprime_of_dvd' fun p hp hd hq =>
      (hno ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,(A.root_iff hp).mp hq⟩).elim

theorem Safe.change (h : A.Safe f R C r P Y L m) (g : A.Safe f R C r P' Y' L m')
    (hk : 0 < k) (hu : k ≤ K) (i j : Fin s) (he : A.r.proj k i = A.r.proj k j) :
    contribution f (m i+k) - contribution f (m' i+k) =
      contribution f (m j+k) - contribution f (m' j+k) := by
  have ht := hu.trans A.range.le
  simp only [split_value A.stock f,h.fixed g hk ht, h.rest hk i j he,g.rest hk i j he]
  ring



def center (A : ArrayData s K H) (m : Fin s → ℕ) := m A.r.c+(K+1)

theorem center_pos (A : ArrayData s K H) (m : Fin s → ℕ) : 0 < A.center m := by
  unfold center;omega

theorem Safe.leftover (h : A.Safe f R C r P Y L m) :
    (A.center m).primeFactors \ P.primeFactors = outside (A.base R P) (A.center m) := by
  have hh := h.trial.stock (by omega : 0 < K+1) A.range A.r.c
  rw [A.empty (by omega) A.range] at hh
  ext p
  rw [mem_sdiff, outside,mem_filter]
  apply and_congr_right
  intro hp
  have hn : p ∉ A.stock := fun ht => notMem_empty p (hh ▸ mem_inter.mpr ⟨hp,ht⟩)
  rw [A.base_iff h.placed _ (Nat.mem_primeFactors.mp hp).1]
  simp [hn]

theorem Safe.short (h : A.Safe f R C r P Y L m) :
    #((A.center m).primeFactors \ P.primeFactors) ≤ 300*(L+(K+1)+1) := by
  rw [h.leftover]
  exact h.trial.cost _ (by omega) _

theorem Safe.isolated (h : A.Safe f R C r P Y L m) (he : f e ≠ 0)
    (touches : touch P.primeFactors e) (hd : e ∣ A.center m) : e ∣ P := by
  obtain ⟨p,hp,hP⟩ := touches
  have hl := h.second _ hP _ he hp
  have hu : p ≤ A.ceilingPrime P :=
    (Nat.le_of_dvd h.placed.1 (Nat.mem_primeFactors.mp hP).2.1).trans (Nat.le_add_left ..)
  have he' := h.third e he p hp hu
  have pow : e ∣ P^R := by
    apply h.sparse.power he
    intro q hq
    obtain ⟨pr,qd,hn⟩ := Nat.mem_primeFactors.mp hq
    by_contra hm
    have hz : q ∈ (A.center m).primeFactors \ P.primeFactors := mem_sdiff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,qd.trans hd,(A.center_pos _).ne'⟩,
       fun ha => hm (Nat.mem_primeFactors.mp ha).2.1⟩
    rw [h.leftover] at hz
    have dis := h.trial.avoid (K+1) (by omega) A.range A.r.c q hz
    have low := dis.resolve_right
      (not_lt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) qd).trans he'))
    exact (hl q hq).not_ge ((low.trans h.wide).trans
      (by unfold floorPrime;omega))
  exact (h.trial.target h.placed (pow.trans (pow_dvd_pow _ (by omega)))).mp hd

theorem Safe.extra (h : A.Safe f R C r P Y L m) :
    contribution f (A.center m) = contribution f P +
      contribution (away P.primeFactors f) (A.center m) := by
  rw [split_value P.primeFactors f (A.center m),split_value P.primeFactors f P]
  have hz : contribution (away P.primeFactors f) P = 0 := by
    apply sum_eq_zero
    intro e he
    by_cases hh : f e = 0
    · simp [away,hh]
    have he' := h.sparse.composite e hh
    obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd he'.1.ne'
    have hm : touch P.primeFactors e :=
      ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpe,(Nat.one_lt_iff_ne_zero_and_ne_one.mp he'.1).1⟩,
        h.placed.prime hp (hpe.trans (Nat.mem_divisors.mp he).1)⟩
    simp [away,hm]
  rw [hz,add_zero]
  apply congrArg (· + _)
  refine contribution_congr (A.center_pos _) h.placed.1 fun e he => ?_
  unfold inside at he
  split at he
  · next he' =>
      exact ⟨h.isolated he he',fun h' => h'.trans
        ((h.trial.target h.placed (dvd_pow_self P (by omega : R+2 ≠ 0))).mpr (dvd_refl _))⟩
  contradiction

theorem Safe.ordered (h : A.Safe f R C r P Y L m) {α : Type} (χ : ℕ → Option α) :
    ∃ u v, word χ (A.center m).primeFactors = u ++ word χ P.primeFactors ++ v ∧
      u.length+v.length ≤ 300*(L+(K+1)+1) := by
  let F := (A.center m).primeFactors
  let S := P.primeFactors
  have side (p) (he : p ∈ F \ S) : p ≤ A.floorPrime ∨ Y < p := by
    have hw : p ∈ outside (A.base R P) (A.center m) := h.leftover ▸ he
    exact (h.trial.avoid _ (by omega : 0 < K+1) A.range A.r.c p hw).imp_left
      fun hu => (hu.trans h.wide).trans (by unfold floorPrime;omega)
  have mid (p) (he : p ∈ S) : A.floorPrime < p ∧ p ≤ Y :=
    ⟨h.placed.2 p he,((Nat.le_of_dvd h.placed.1 (Nat.mem_primeFactors.mp he).2.1).trans
      (Nat.le_add_left ..)).trans h.cap⟩
  have hh := sandwich χ F S _ _ side mid
  rw [inter_eq_right.mpr (show S ⊆ F from h.trial.support h.placed)] at hh
  refine ⟨_,_,hh,(Nat.add_le_add (word_length _ _) (word_length _ _)).trans ?_⟩
  simp only [lt_iff_not_ge,card_filter_add_card_filter_not]
  exact h.short

end ArrayData


def Beyond (N P : ℕ) := 0 < P ∧ ∀ p ∈ P.primeFactors, N < p

theorem design_trials {α : Type} [Finite α] [DecidableEq α] {χ : ℕ → Option α}
    {f : ℕ → ℤ} {R C : ℕ} (hf : Sparse f R C) (rich : Rich χ) (g d M : ℕ) :
    ∃ (H : ℕ) (A : ArrayData (12^g) (4*g) H) (r N : ℕ),
      #A.stock + M ≤ H ∧ Synchronized χ d (4*g) A.r.proj A.q A.f ∧
      ∀ P, Beyond N P → ∃ Y m, A.Safe f R C r P Y (4*g) m := by
  obtain ⟨H,_,ha⟩ := design rich g d M
  obtain ⟨L,hL,hb⟩ := hf.bound (2*12^g*H)
  obtain ⟨A,hD,hs,hy⟩ := ha L
  have hw : (12:ℕ)^g ≤ 2^(4*g) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨r,hr⟩ := A.trials hw R
  obtain ⟨N,hN,hp⟩ := hf.bound A.floorPrime
  refine ⟨H,A,r,N,hs,hy,fun P hP => ?_⟩
  have h : A.Place P := ⟨hP.1,fun p hm => hN.trans_lt (hP.2 _ hm)⟩
  obtain ⟨Y,hY,ht⟩ := hf.bound (A.ceilingPrime P)
  obtain ⟨m,hm⟩ := hr P h Y
  exact ⟨Y,m,hm,h,hf,fun e he p hpe hl => (hb _ he _ hpe hl).trans hD,
    fun p hp' e he hpe => hp.above he hpe (hP.2 _ hp'),hY,ht,hL.trans hD⟩

end PrimeWords
