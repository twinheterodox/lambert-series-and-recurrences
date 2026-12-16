module

public import PrimeWords.Axis

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


structure ArrayData (s K H : ℕ) where
  r : Axis s K H
  D : ℕ
  a : ℕ
  f : Fin s → ℕ → ℕ
  range : K < H
  wide : H < D
  top : ∀ k ≤ H, ∀ i, r.proj k i < D
  pos : 0 < a
  apart : ∀ i j, i ≠ j → (den D a r.u i).Coprime (den D a r.u j)
  large : ∀ i, ∀ p ∈ (den D a r.u i).primeFactors, D < p
  early : ∀ i p, f i p ≤ K

namespace ArrayData

variable {s K H : ℕ} (A : ArrayData s K H)

def q := den A.D A.a A.r.u
def off (i : Fin s) := A.D.factorial * A.r.v i
def shift (k : ℕ) (i : Fin s) := A.off i + A.q i * k
def point := A.shift (K+1) A.r.c
def stock := univ.biUnion (fun i => (A.q i).primeFactors)
def visible := displayed A.r.proj A.q A.f

theorem positive (i) : 0 < A.q i := Nat.add_pos_left A.pos _
theorem shift_pos (k) (hk : 0 < k) (i) : 0 < A.shift k i :=
  Nat.add_pos_right _ (Nat.mul_pos (A.positive _) hk)

theorem shift_eq (k i) :
    A.shift k i = k*A.a + A.D.factorial * A.r.proj k i := by
  unfold shift q off den Axis.proj;ring

theorem point_unique {k i} (hk : K < k) (he : A.shift k i = A.point) :
    k = K+1 ∧ i = A.r.c := by
  unfold point at he
  rw [A.shift_eq,A.shift_eq,Axis.proj,Axis.proj,A.r.origin.1,mul_zero,add_zero] at he
  have hm := A.r.min i
  have hh : A.r.v A.r.c ≤ A.r.v i+k*A.r.u i :=
    hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk.le) _)
  have h₁ : k = K+1 := by
    have : k*A.a ≤ (K+1)*A.a := by nlinarith [Nat.mul_le_mul_left A.D.factorial hh]
    have := Nat.le_of_mul_le_mul_right this A.pos
    omega
  refine ⟨h₁,A.r.inj ?_⟩
  have hz : A.r.v i+k*A.r.u i = A.r.v A.r.c := by
    rw [← h₁] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) (Nat.add_left_cancel he)
  rw [A.r.origin.1];nlinarith

theorem mem_stock {p : ℕ} (hp : p ∈ A.stock) : p.Prime ∧ A.D < p := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact ⟨(Nat.mem_primeFactors.mp hi).1,A.large i p hi⟩

theorem empty {k : ℕ} (hk : K < k) (hh : k ≤ H) (i) : A.visible k i = ∅ := by
  have hp : peers A.r.proj k i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hne,he⟩ := peers_iff.mp hj
    exact hne (A.r.late k hk hh he)
  have ht : ((A.q i).primeFactors.filter fun p => A.f i p = k) = ∅ :=
    eq_empty_of_forall_notMem fun p h => (A.early i p).not_gt ((mem_filter.mp h).2.symm ▸ hk)
  simp [visible,displayed,portion,hp,ht]

def topShift := univ.sup (A.shift H)

theorem shift_bound {k : ℕ} (hk : k ≤ H) (i : Fin s) : A.shift k i ≤ A.topShift :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left (A.q i) hk) (A.off i)).trans
    (le_sup (f:=A.shift H) (mem_univ i))

def size := univ.sup A.q + univ.sup A.off

theorem shift_size (k i) : A.shift k i ≤ A.size*(k+1) := by
  have hq : A.q i ≤ A.size :=
    (le_sup (f:=A.q) (mem_univ i)).trans (Nat.le_add_right ..)
  have ho : A.off i ≤ A.size :=
    (le_sup (f:=A.off) (mem_univ i)).trans (Nat.le_add_left ..)
  rw [shift,mul_add,mul_one,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hq) ho

end ArrayData


/-- The horizon can be fixed before the avoidance threshold is known. -/
theorem design {α : Type} [Finite α] [DecidableEq α] {χ : ℕ → Option α}
    (r : Rich χ) (g d M : ℕ) :
    ∃ H, 4*g < H ∧ ∀ L, ∃ A : ArrayData (12^g) (4*g) H,
      L ≤ A.D ∧ #A.stock + M ≤ H ∧ Synchronized χ d (4*g) A.r.proj A.q A.f := by
  let s := 12^g
  let K := 4*g
  have hs : 0 < s := by unfold s;positivity
  let _ : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨l,hl⟩ := mask_bounded (Fin s) α d K s (s*(20000*s))
  let H := s*(l.length+20000*s)+M+K+1
  have hk : K < H := by unfold H;omega
  refine ⟨H,hk,fun L => ?_⟩
  obtain ⟨ax⟩ := axes g H
  let D := L + 2*s + H + univ.sup ax.u + univ.sup (ax.proj H) + 1
  have top (k) (hk : k ≤ H) (i) : ax.proj k i < D := by
    have hl : ax.proj k i ≤ ax.proj H i :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
    have hb := le_sup (f:=ax.proj H) (mem_univ i)
    unfold D
    omega
  have ub (i) : ax.u i < D := by
    have := le_sup (f:=ax.u) (mem_univ i)
    unfold D;omega
  obtain ⟨T,ht,tl,tb,te⟩ := layout r (Fin s) l D
  obtain ⟨a,N,R,hn,P⟩ := pack ax.inj ub (by rw [Fintype.card_fin];unfold D s;omega) tb te
  have mask : Mask (Fin s) d K l := by unfold Mask;rw [Fintype.card_fin];exact hl
  obtain ⟨f,hf⟩ := aligned ax.proj P mask ht
  have large (i) (p) (hp : p ∈ (den D a ax.u i).primeFactors) : D < p := by
    rw [P.primes] at hp
    exact (mem_union.mp hp).elim (fun h => (P.low i p h).1)
      (fun h => hn.trans_lt (P.high i p h))
  let A : ArrayData s K H := ⟨ax,D,a,f,hk,by unfold D;omega,top,P.pos,P.apart,large,hf.1⟩
  refine ⟨A,show L ≤ D by unfold D;omega,?_,hf⟩
  have card (i : Fin s) : #(A.q i).primeFactors ≤ l.length + 20000*s := by
    change #(den D a ax.u i).primeFactors ≤ _
    rw [P.primes]
    have hu := P.cap i
    rw [Fintype.card_fin] at hu
    exact (card_union_le _ _).trans (Nat.add_le_add (tl i).le hu)
  have hc : #A.stock ≤ s*(l.length+20000*s) :=
    (card_biUnion_le_card_mul _ _ _ (fun i _ => card i)).trans (by simp)
  unfold H
  omega

end PrimeWords
