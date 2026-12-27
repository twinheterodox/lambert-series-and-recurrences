module
public import Patterns.Join

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}
variable {W₀ r₀ X t n : ℕ} {P : Finset ℕ} {f : ℕ → ℤ} {small : ℕ → ℕ}
open Real

structure Layout (K s D c L M : ℕ) (u β : ℝ) : Prop where
  limits : RowBudget K s D β
  margin : Margin K c L M u
  free : 2*(D*places K+1) ≤ K

variable {D : ℕ} {β : ℝ}

theorem Layout.rows (e : Layout K s D c L M u β) (gt : PrimeProgressions)
    (hh : K+1 ≤ H) (hw : 0 < W₀) (hp : ∀ j ≤ H, Spare W₀ (Nat.gcd (r₀+j) W₀))
    (t Z : ℕ) :
    ∃ a : Bundle K H s L M Z W₀ r₀ t, Fintype.card a.Idx ≤ bound K s D ^ s := by
  let Λ := H*rad K (s+1)+8*(K+H+1)
  have hH : H*rad K (s+1) ≤ Λ := Nat.le_add_right _ _
  have hl : 8*(K+H+1) ≤ Λ := Nat.le_add_left _ _
  have hl' : 1 < Λ := by omega
  have hk := e.limits.large
  suffices ∀ k ≤ s, ∃ (a : Bundle K H k L M Z W₀ r₀ t) (S : Finset ℕ) (A B : ℕ),
      Fintype.card a.Idx ≤ bound K s D ^ k ∧ Λ ≤ A ∧ Frame s Λ k A B S ∧
      ∀ i, Ready S K B (rad K k) (a.h i) by
    obtain ⟨a,_,_,_,ha,_⟩ := this s le_rfl
    exact ⟨a,ha⟩
  intro k hks
  induction k with
  | zero =>
    obtain ⟨a,hc,he⟩ := base_case (K:=K) (L:=L) (M:=M) (Z:=Z) (t:=t) hw hp
    refine ⟨a,∅,Λ,1,by rw [hc,pow_zero],le_rfl,first_frame hl' (by omega) _,?_⟩
    intro i
    rw [show a.h i = _ from funext (he i)]
    exact start_ready _ _
  | succ k ih =>
    have hs : k ≤ s := by omega
    obtain ⟨a,S,A,B,ha,hA,hf,hr⟩ := ih hs
    have hD := hf.count.trans (e.limits.dim k hs)
    have hd := hD.trans e.limits.upper
    have hL := e.limits.slots
    have sz : Sized S K H (width K k) (rad K k) A B Λ :=
      ⟨hf.basis hs,rad_room hk hh hH hs _ hd,hl.trans hA,hA,by omega,hf.max⟩
    obtain ⟨α,Δ,d⟩ := choose gt sz (by omega) a.modpos Z s
    have hm : room S K (width K k) (rad K k) := by
      have h := e.free
      have hd' := Nat.mul_le_mul_right (places K) (Nat.le_of_succ_le hD)
      unfold room width
      have hb : 4*(Fintype.card ↥S * places K+1)*2 ≤ 4*K := by omega
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hb
    obtain ⟨b,hb,hr'⟩ := a.append d e.margin hm hr hf hs
    let A' := A + Δ + α*B
    refine ⟨b,advance S B α Δ,A',α*B,?_,by unfold A'; omega,
      hf.next (by unfold A'; omega) d.hd (by unfold A'; omega) d.size'.2.2.2.2.2
        (by unfold A'; omega),fun i => (hr' i).relax (rad_next hk hL hd _)⟩
    rw [hb,pow_succ]
    apply Nat.mul_le_mul ha
    have ht := card_le_card (inside (S:=S) (K:=K) (m:=width K k) (R:=rad K k) (u:=u) (c:=c))
    refine ht.trans ?_
    simpa only [number,Pick,Fintype.card_coe] using rad_number S hk hs hD

#print axioms Patterns.Prism.Layout.rows

end Prism

end Patterns
