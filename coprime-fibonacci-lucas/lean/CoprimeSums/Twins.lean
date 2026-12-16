module

public import CoprimeSums.Generated

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

def twin (a b : F) (i : ℕ) := if i = 1 then a else if i = 3 then b else 0

def four (α a b : F) (n : ℕ) :=
  (a*(α⁻¹^n) + b*(α⁻¹^n)^3)/(1-(α⁻¹^n)^4)

theorem block_four (α a b : F) (n : ℕ) : block α 4 n (twin a b) = four α a b n := by
  unfold block four
  rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
  norm_num [twin,pow_mul]

theorem twin_ne (a b : F) : (∃ i < 4, twin a b i ≠ 0) ↔ a ≠ 0 ∨ b ≠ 0 := by
  constructor
  · rintro ⟨i,_,he⟩
    by_contra! hh
    simp [twin,hh] at he
  · rintro (h|h)
    · exact ⟨1,by decide,by simp [twin,h]⟩
    · exact ⟨3,by decide,by simp [twin,h]⟩

theorem twins [NumberField F] (h : Base σ α) (hp : ∀ n ∈ S, 0 < n)
    (hs : S.Pairwise Nat.Coprime) {a b : ℕ → F} (hab : (Set.range fun n => (a n,b n)).Finite) :
    Summable (fun n => if n ∈ S then σ (four α (a n) (b n) n) else 0) ∧
     ((∑' n, if n ∈ S then σ (four α (a n) (b n) n) else 0) ∈ Set.range σ ↔
        {n ∈ S | a n ≠ 0 ∨ b n ≠ 0}.Finite) := by
  have hc : (Set.range fun n => twin (a n) (b n)).Finite :=
    (hab.image (fun p => twin p.1 p.2)).subset (by rintro _ ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩)
  have hh := periodic h (by decide : 0 < 4) hc hp hs
  unfold lambert at hh
  simpa only [block_four,used,twin_ne] using hh
end CoprimeSums
