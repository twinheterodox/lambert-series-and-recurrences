module
public import Patterns.RoutePrimes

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

def savings {ι : Type*} [Fintype ι] (K L k : ℕ) (h : ι → ℕ → ℤ) :=
  ∀ j, 1 ≤ j → j ≤ K →
    (2^L)^k * (univ.image fun i => h i j).card ≤ 4^k * Fintype.card ι

structure Bundle (K H k L M Z W₀ r₀ t : ℕ) where
  Idx : Type
  [inst : Fintype Idx]
  pos : 0 < Fintype.card Idx
  W : ℕ
  r : ℕ
  h : Idx → ℕ → ℤ
  path : Idx → Finset ℕ
  modpos : 0 < W
  growth : ∃ Y : ℕ, W = W₀*Y ∧ W₀.Coprime Y ∧ Ω Y ≤ 2*k*Fintype.card Idx
  prev : ∀ i j y, At r W y (h i j) → Nat.gcd y W₀ = Nat.gcd (r₀+j) W₀
  line : ∀ i, Route K H k M Z W r (fun j => Nat.gcd (r₀+j) W₀) (path i) (h i)
  mid : ∃ X ≤ W, ∀ i, Count (path i) X = min k t
  unique : ∀ i i' j j', K < j → j ≤ H → 1 ≤ j' → j' ≤ H →
    h i j = h i' j' → i = i' ∧ j = j'
  few : savings K L k h

attribute [instance] Bundle.inst

lemma base_case (hw : 0 < W₀) (hp : ∀ j ≤ H, Spare W₀ (Nat.gcd (r₀+j) W₀)) :
    ∃ a : Bundle K H 0 L M Z W₀ r₀ t, Fintype.card a.Idx = 1 ∧ ∀ i j, a.h i j = j := by
  have hprev (j y : ℕ) (hy : At r₀ W₀ y j) : Nat.gcd y W₀ = Nat.gcd (r₀+j) W₀ :=
    hy.same (by unfold At; rw [Nat.cast_add])
  let a : Bundle K H 0 L M Z W₀ r₀ t :=
    { Idx := Unit, pos := by simp, W := W₀, r := r₀, h := fun _ j => j, path := fun _ => ∅
      modpos := hw
      growth := ⟨1,by simp⟩
      prev := fun _ => hprev
      line := fun _ => by
        refine ⟨rfl,by simp [bulk],by simp [bulk],?_⟩
        intro j _ hj y hy
        rw [hprev j y hy]
        exact ⟨hp j hj,∅,by simp [bulk]⟩
      mid := ⟨0,Nat.zero_le _,by simp [Count]⟩
      unique := fun _ _ _ _ _ _ _ _ he => ⟨Subsingleton.elim _ _,by exact_mod_cast he⟩
      few := fun _ _ _ => by simp }
  exact ⟨a,by simp [a],fun _ _ => rfl⟩

namespace Chosen
variable (d : Chosen S K H m R A B Λ W Z s α Δ)
include d

lemma save {ι : Type} [Fintype ι] {h : ι → ℕ → ℤ}
    (hz : Margin K c L M u) (hm : room S K m R)
    (hr : ∀ i, Ready S K B R (h i)) (hs : savings K L k h) :
    savings K L (k+1) (ι:=ι × ↥(kept S K c m R u))
      (fun i j => output S K m B α Δ (h i.1 j) i.2.val) := by
  intro j hj hj'
  let D := kept S K c m R u
  let E := univ.image fun i => h i j
  let F (x : ℤ) := D.image (output S K m B α Δ x)
  let G := univ.image fun i : ι × ↥D => output S K m B α Δ (h i.1 j) i.2.val
  have hsub : G ⊆ E.biUnion F := by
    apply image_subset_iff.mpr
    exact fun i _ => mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_univ i.1),
      mem_image_of_mem _ i.2.property⟩
  have hb : 2^L * G.card ≤ E.card * (4*D.card) := by
    refine (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (d.fibre hz hm (hr i) hj hj').2
  rw [pow_succ,pow_succ,Fintype.card_prod,Fintype.card_coe,mul_assoc]
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (hs j hj hj')).trans_eq ?_
  ring

end Chosen
end Prism

end Patterns
