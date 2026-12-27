module
public import Patterns.PrimeRead

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}

abbrev kept (S : Finset ℕ) (K c m R : ℕ) (u : ℝ) := trim ↥S K c m R u
def room (S : Finset ℕ) (K m R : ℕ) := 4*(Fintype.card ↥S * places K+1)*(2*R) ≤ m
lemma inside : kept S K c m R u ⊆ strings ↥S K m :=
  (filter_subset _ _).trans subset
lemma present (hz : Margin K c L M u) (hm : room S K m R) :
    0 < (kept S K c m R u).card := by
  have := (full_pos ↥S K c m).trans_le (cost ↥S hz.toFeasible hm)
  exact Nat.pos_of_mul_pos_left this

namespace Chosen
variable (d : Chosen S K H m R A B Λ W Z s α Δ)
include d
variable {f : ℕ → ℤ}

lemma fibre (hz : Margin K c L M u) (hm : room S K m R)
    (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ K) :
    let F := output S K m B α Δ (f j)
    let P := kept S K c m R u
    (∀ w : ↥P, (seen P m B α Δ (f j) (F w.val)).card ≤ 2^M) ∧
    2^L * (P.image F).card ≤ 4*P.card := by
  intro F P
  obtain ⟨v,hv,h⟩ := hr.early j hj hj'
  have he : f j = (j:ℤ)*B + dot (gen S) v := by linarith
  have hf (x y : StringAt ↥S K) :
      F x = F y ↔ proj K m B (f j) (gen S) x = proj K m B (f j) (gen S) y := by
    simp only [F,output,add_right_inj,mul_right_inj' (by exact_mod_cast d.hd.ne' : (Δ:ℤ) ≠ 0)]
  obtain ⟨h₁,h₂⟩ := estimate hz d.sz.basis d.sz.room.gap hv hm hj hj' he hf
  refine ⟨fun w => le_trans ?_ (h₁ _ w.property),h₂⟩
  exact card_le_card_of_injOn Subtype.val
    (fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩) Subtype.val_injective.injOn

lemma late (ht : T ⊆ strings ↥S K m) (hr : Ready S K B R f)
    (h : Frame s Λ k A B S) (hk : k ≤ s) (hj : K < j) (hj' : j ≤ H) (w : ↥T) :
    seen T m B α Δ (f j) (output S K m B α Δ (f j) w.val) = {w} := by
  ext v
  rw [seen,mem_filter,mem_singleton]
  exact ⟨fun hv => Subtype.ext (hr.separate d.hk h hk d.sz.room hj hj' α d.hd
    (ht v.property) (ht w.property) hv.2),by rintro rfl; exact ⟨mem_univ _,rfl⟩⟩

lemma sizes (ht : T ⊆ strings ↥S K m) :
    W.Coprime (add T m B α Δ) ∧ 0 < add T m B α Δ ∧
    Ω (add T m B α Δ) = 2*T.card := by
  have hp (i : ↥T) := d.labels _ (ht i.property)
  have hp' (i : ↥T) : 0 < label T m B α Δ i ^ 2 := pow_pos (hp i).pos 2
  refine ⟨Nat.Coprime.prod_right (fun i _ => d.old_cop ht i),prod_pos (fun i _ => hp' i),?_⟩
  rw [add,Ω_prod _ hp']
  have he (i : ↥T) : Ω (label T m B α Δ i ^ 2) = 2 := by
    rw [label,Ω_square (hp i).pos,Ω,Nat.primeFactorsList_prime (hp i)]; rfl
  simp only [he,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_comm]

end Chosen
end Prism

end Patterns
