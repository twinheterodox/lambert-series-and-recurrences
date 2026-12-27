module
public import Patterns.Distinguish
public import Patterns.Divisor

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q r : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}

def top (K : ℕ) := (K+1)*(K+2)
def primes (Z : ℕ) (V : Finset ℕ) := Layer.avail (Z:ℝ) ∅ V

structure Readable (A : Set ℕ) (Z a k : ℕ) {ι : Type} (p : ι → Finset ℕ)
    (v : ι → ℕ) : Prop where
  witness : ∃ R : Finset ℕ, primes Z R ∧ R.card + Ω a ≤ k ∧
    (∀ i, p i ⊆ R) ∧ ∀ i, v i = count A (a * bulk (R \ p i))

structure Packet (a k s : ℕ) {ι : Type} (p : ι → Finset ℕ) : Prop where
  pos : 0 < a
  le : a ≤ top k
  sizes : ∀ i, (p i).card = s
  split : ∃ X, ∀ i, Count (p i) X = s/2

theorem base_size (ho : Origin a L H W₀ r₀) (hj : j ≤ K) :
    0 < small r₀ W₀ j ∧ small r₀ W₀ j ≤ top K :=
  ⟨Nat.gcd_pos_of_pos_right _ ho.pos,(ho.growth j).trans (Nat.mul_le_mul
    (Nat.add_le_add_right hj _) (Nat.add_le_add_right hj _))⟩

namespace Trial.Choice
variable {d : Trial g T} (c : Choice d b P z)
include c

theorem early (hx : Z ≤ X) (hj : 1 ≤ j) (hj' : j ≤ K) (i : B.Idx) :
    ∃ R : Finset ℕ, primes Z R ∧ R.card ≤ s*2^M + P ∧
      d.y i j z = Signal.small r₀ W₀ j * bulk R := by
  have hl := g.low
  obtain ⟨hs,hq⟩ := c.legal i j hj (Or.inl hj')
  obtain ⟨_,E,_,hc,hp,he,_⟩ := g.facts hj (hj'.trans (hl.le.trans g.high)) (d.residue i j z)
  have hd : Disjoint E (d.q i j z).primeFactors := by
    apply disjoint_left.mpr
    intro p h1 h2
    obtain ⟨h2,h3,_⟩ := Nat.mem_primeFactors.mp h2
    exact h2.coprime_iff_not_dvd.mp ((d.cop i hj (hj'.trans (hl.le.trans g.high)) z).of_dvd_left h3)
      ((hp p h1).2.2.trans (dvd_mul_right _ _))
  refine ⟨E ∪ (d.q i j z).primeFactors,?_,?_,?_⟩
  · intro p h
    rcases mem_union.mp h with h|h
    · exact ⟨(hp p h).1,Nat.cast_lt.mpr (hp p h).2.1,notMem_empty _⟩
    · obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨h1,Nat.cast_lt.mpr (hx.trans_lt (hq.2.2 p h1 h2)),notMem_empty _⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add hc ((omega_sf hs) ▸ hq.2.1))
  · rw [d.factor,y,he,ite_eq_right (show j ≠ L by omega),mul_one,bulk,bulk,
      prod_union hd,Nat.prod_primeFactors_of_squarefree hs,mul_assoc]

theorem fibre (hx : Z ≤ X) (hz : top K ≤ Z) (hj : 1 ≤ j) (hj' : j ≤ K)
    (hc : s*2^M + P + Ω (Signal.small r₀ W₀ j) ≤ K)
    {ι : Type} [Nonempty ι] (f : ι → B.Idx) (he : ∀ i i', B.h (f i) j = B.h (f i') j) :
    Readable A Z (Signal.small r₀ W₀ j) K (fun i => B.path (f i))
      (fun i => count A (d.m (f i) z + j)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨R,hR,hc',hY⟩ := c.early hx hj hj' (f i₀)
  have hY' (i : ι) : bulk (B.path (f i)) * (d.m (f i) z + j) = Signal.small r₀ W₀ j * bulk R := by
    rw [← d.identity,d.equal _ _ _ (he i i₀)]
    exact hY
  have hsub (i : ι) : B.path (f i) ⊆ R := by
    intro p hp
    obtain ⟨_,E,hs,_,hpr,_⟩ := g.facts hj (hj'.trans (g.low.le.trans g.high)) (d.residue (f i) j z)
    obtain ⟨hp',hpZ,_⟩ := hpr _ (hs hp)
    have hpd : p ∣ Signal.small r₀ W₀ j * bulk R := by
      rw [← hY' i]; exact (bulk_dvd hp).trans (dvd_mul_right _ _)
    obtain ⟨ha,ha'⟩ := base_size g.origin hj'
    have hd := (hp'.dvd_mul.mp hpd).resolve_left fun h =>
      hpZ.not_ge ((Nat.le_of_dvd ha h).trans (ha'.trans hz))
    have hR' : Layer.avail (Z:ℝ) ∅ R := hR
    rw [← hR'.factors]
    exact Nat.mem_primeFactors.mpr ⟨hp',hd,hR'.prod_pos.ne'⟩
  refine ⟨R,hR,by omega,hsub,fun i => congrArg (count A) ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (prodpos (B:=B) (f i))
  rw [hY']
  have hs : bulk (R \ B.path (f i)) * bulk (B.path (f i)) = bulk R := prod_sdiff (hsub i)
  rw [← hs]; ac_rfl

end Trial.Choice
end Signal

end Patterns
