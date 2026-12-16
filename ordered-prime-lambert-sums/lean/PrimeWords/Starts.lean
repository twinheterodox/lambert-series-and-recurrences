module

public import PrimeWords.ArrayData
public import PrimeWords.Joint

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace ArrayData
open Screen

variable {s K H : ℕ} (A : ArrayData s K H)

def root := ∏ i, A.q i
def modulus (d : ℕ) := A.root ^ (d+2)

theorem modulus_pos (d : ℕ) : 0 < A.modulus d :=
  pow_pos (prod_pos fun i _ => A.positive i) _

theorem dvd_root (i : Fin s) : A.q i ∣ A.root := dvd_prod_of_mem _ (mem_univ i)

theorem root_iff {p : ℕ} (hp : p.Prime) : p ∣ A.root ↔ p ∈ A.stock := by
  constructor
  · intro h
    obtain ⟨i,_,hd⟩ := from_prod hp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,hd,(A.positive i).ne'⟩⟩
  intro h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  exact (Nat.mem_primeFactors.mp hi).2.1.trans (A.dvd_root i)

theorem modulus_iff (d : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ A.modulus d ↔ p ∈ A.stock := by
  rw [← A.root_iff hp]
  exact ⟨fun h => hp.dvd_of_dvd_pow h,fun h => h.trans (dvd_pow_self _ (by omega))⟩

structure Starts (n : ℕ) (m : Fin s → ℕ) : Prop where
  eq : ∀ i, n + A.off i = A.q i * m i
  keep : ∀ i, ∀ p ∈ (A.q i).primeFactors, ∀ k ≤ H, p ∣ m i + k ↔ A.f i p = k

theorem start_class (d : ℕ) :
    ∃ r, ∀ n, n ≡ r [MOD A.modulus d] → ∃ m, A.Starts n m := by
  have solve (i : Fin s) : ∃ b, ∀ p ∈ (A.q i).primeFactors, p ∣ b + A.f i p := by
    have hp := fun p (h : p ∈ (A.q i).primeFactors) => (Nat.mem_primeFactors.mp h).1
    obtain ⟨b,hb⟩ := Nat.chineseRemainderOfFinset (fun p => neg p (A.f i p))
      id (A.q i).primeFactors (fun p h => (hp p h).ne_zero)
      (fun p h q g ne => (Nat.coprime_primes (hp p h) (hp q g)).mpr ne)
    refine ⟨b,fun p h => (neg_eq (hp p h).pos).mp ?_⟩
    exact (show b%p = neg p (A.f i p)%p from hb p h).trans (Nat.mod_eq_of_lt
      (neg_lt _ _ (hp p h).pos))
  choose b hb using solve
  let a := fun i => neg (A.q i^2) (A.off i) + A.q i*b i
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset a (fun i => A.q i^2) univ
    (fun i _ => (pow_pos (A.positive i) _).ne')
    (fun i _ j _ h => ((A.apart i j h).pow_left 2).pow_right 2)
  refine ⟨r,fun n hn => ?_⟩
  have per (i) : ∃ t, n+A.off i=A.q i*t ∧ t ≡ b i [MOD A.q i] := by
    have hq : A.q i^2 ∣ A.modulus d :=
      (pow_dvd_pow_of_dvd (A.dvd_root i) 2).trans (pow_dvd_pow _ (by omega))
    have he := (hn.of_dvd hq).trans (hr i (mem_univ i))
    have hp := pow_pos (A.positive i) 2
    have h₁ : (A.q i)^2 ∣ neg (A.q i^2) (A.off i)+A.off i :=
      (neg_eq hp).mp (Nat.mod_eq_of_lt (neg_lt _ _ hp))
    have h₂ : n+A.off i ≡ A.q i*b i [MOD A.q i^2] := by
      apply (he.add_right (A.off i)).trans
      unfold a
      rw [add_right_comm]
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h₁).add_right (A.q i*b i)
    have h₃ := (h₂.dvd_iff (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).mpr (dvd_mul_right _ _)
    obtain ⟨t,ht⟩ := h₃
    rw [ht,sq] at h₂
    exact ⟨t,ht,Nat.ModEq.mul_left_cancel' (A.positive i).ne' h₂⟩
  choose m hm hg using per
  refine ⟨m,hm,fun i p hp k hk => ?_⟩
  have ht : H < p := A.wide.trans (A.large i p hp)
  have hd : p ∣ m i + A.f i p :=
    (((hg i).add_right _).dvd_iff (Nat.mem_primeFactors.mp hp).2.1).mpr (hb i p hp)
  refine ⟨fun h => ?_,fun h => h ▸ hd⟩
  have hh := (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr h).symm
  exact (hh.add_left_cancel' _).eq_of_lt_of_lt
    ((A.early i p).trans_lt (A.range.trans ht)) (hk.trans_lt ht)



variable {A} {n n' k : ℕ} {m m' : Fin s → ℕ}

theorem Starts.eval (h : A.Starts n m) (k i) : n + A.shift k i = A.q i*(m i+k) := by
  rw [shift,← add_assoc,h.eq,mul_add]

theorem Starts.transfer (h : A.Starts n m) (h' : A.Starts n' m') {d : ℕ}
    (hn : n ≡ n' [MOD A.modulus d]) (i : Fin s) : m i ≡ m' i [MOD A.root ^ d] := by
  have hq : A.q i*A.root^d ∣ A.modulus d := by
    unfold modulus
    rw [pow_add,mul_comm]
    exact Nat.mul_dvd_mul (dvd_refl _) ((A.dvd_root i).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))
  have he := (hn.of_dvd hq).add_right (A.off i)
  rw [h.eq,h'.eq] at he
  exact Nat.ModEq.mul_left_cancel' (A.positive i).ne' he

theorem Starts.fiber (h : A.Starts n m) (hk : k ≤ H) (i j : Fin s)
    {p : ℕ} (hp : p ∈ (A.q j).primeFactors) :
    p ∣ n + A.shift k i ↔ A.r.proj k j = A.r.proj k i := by
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  have hl := A.large j p hp
  have hj : p ∣ n + A.shift k j := by
    rw [h.eval];exact dvd_mul_of_dvd_left dv _
  rw [A.shift_eq] at hj ⊢
  refine ⟨fun he => ?_,fun e => e ▸ hj⟩
  have hc := (Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr he).symm
  have ha := pr.coprime_iff_not_dvd.mpr (mt (Nat.Prime.dvd_factorial pr).mp hl.not_ge)
  have hh := Nat.ModEq.cancel_left_of_coprime ha ((hc.add_left_cancel' _).add_left_cancel' _)
  exact hh.eq_of_lt_of_lt ((A.top k hk j).trans hl) ((A.top k hk i).trans hl)

theorem Starts.read (h : A.Starts n m) (hk : 0 < k) (hu : k ≤ H) (i : Fin s) :
    (m i+k).primeFactors ∩ A.stock = A.visible k i := by
  have ne : m i+k ≠ 0 := by omega
  have other (p) (j) (hp : p ∈ (A.q j).primeFactors) (hj : j ≠ i)
      (eq : A.r.proj k j = A.r.proj k i) : p ∣ m i+k := by
    have hd := (h.fiber hu i j hp).mpr eq
    rw [h.eval] at hd
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact (pr.dvd_mul.mp hd).resolve_left (pr.coprime_iff_not_dvd.mp
      ((A.apart j i hj).of_dvd dv (dvd_refl _)))
  ext p
  constructor
  · intro ht
    obtain ⟨hp,hs⟩ := mem_inter.mp ht
    obtain ⟨j,_,hh⟩ := mem_biUnion.mp hs
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    by_cases he : j = i
    · subst j
      exact mem_union_right _ (mem_filter.mpr ⟨hh,(h.keep i p hh k hu).mp hd⟩)
    have hh' : p ∣ n + A.shift k i := by rw [h.eval];exact dvd_mul_of_dvd_right hd _
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨j,peers_iff.mpr ⟨he,(h.fiber hu i j hh).mp hh'⟩,hh⟩)
  intro hd
  have per (j) (hh : p ∈ (A.q j).primeFactors) (h₁ : p ∣ m i+k) :
      p ∈ (m i+k).primeFactors ∩ A.stock :=
    mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hh).1,h₁,ne⟩,
      mem_biUnion.mpr ⟨j,mem_univ _,hh⟩⟩
  rcases mem_union.mp hd with h₁|h₁
  · obtain ⟨j,hj,hp⟩ := mem_biUnion.mp h₁
    obtain ⟨ne,e⟩ := peers_iff.mp hj
    exact per j hp (other _ j hp ne e)
  obtain ⟨hh,hg⟩ := mem_filter.mp h₁
  exact per i hh ((h.keep i p hh k hu).mpr hg)

end ArrayData

end PrimeWords
