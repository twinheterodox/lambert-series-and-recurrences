module

public import RareRepeats.LambertVariation.Message
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

variable {E S T : Finset ℕ} {g : Finset ℕ → ℤ}

/-- Subsets whose all-zero faces have odd sum. -/
def spectrum (E : Finset ℕ) (g : Finset ℕ → ℤ) :=
  E.powerset.filter fun S => ¬(2:ℤ) ∣ ∑ T ∈ S.powerset, g T

theorem invert (T : Finset ℕ) (g : Finset ℕ → ℤ) :
    (2:ℤ) ∣ (∑ S ∈ T.powerset, ∑ R ∈ S.powerset, g R) - g T := by
  have eq : (∑ S ∈ T.powerset, ∑ R ∈ S.powerset, g R) =
      ∑ R ∈ T.powerset, 2^(T \ R).card * g R := by
    calc
      _ = ∑ S ∈ T.powerset, ∑ R ∈ T.powerset, if R ⊆ S then g R else 0 := by
        refine sum_congr rfl ?_
        intro S hS
        rw [← sum_filter,show T.powerset.filter (· ⊆ S) = S.powerset by
          ext R; simp only [mem_filter,mem_powerset]
          exact and_iff_right_of_imp fun h => h.trans (mem_powerset.mp hS)]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro R hR
        rw [← sum_filter,sum_const,nsmul_eq_mul,completions T R (mem_powerset.mp hR)]
        push_cast
        rfl
  rw [eq,← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl T))]
  simp only [show T \ T = ∅ by simp,card_empty,pow_zero,one_mul,add_sub_cancel_left]
  apply dvd_sum
  intro R hR
  obtain ⟨hne,hs⟩ := mem_erase.mp hR
  have h := mem_powerset.mp hs
  have hh := card_lt_card (show R ⊂ T from ⟨h,fun u => hne (Subset.antisymm h u)⟩)
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by rw [card_sdiff_of_subset h];omega)) _

theorem value (hg : ∀ T, g T = 0 ∨ g T = 1) (ht : T ⊆ E) :
    bit (spectrum E g) T = g T := by
  let F (U : Finset ℕ) := ∑ R ∈ U.powerset, g R
  let J := T.powerset.filter (fun U => ¬(2:ℤ) ∣ F U)
  have e : (spectrum E g).filter (· ⊆ T) = J := by
    ext R
    simp only [J,F,spectrum,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ht,h.2⟩,h.1⟩⟩
  have h1 : (2:ℤ) ∣ (∑ U ∈ T.powerset, F U) - J.card := by
    have hs : (J.card:ℤ) = ∑ U ∈ T.powerset, if ¬(2:ℤ) ∣ F U then (1:ℤ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [hs,← sum_sub_distrib]
    apply dvd_sum
    intro U _
    split <;> omega
  have h2 : (2:ℤ) ∣ (J.card:ℤ)-g T := by
    have h3 : (2:ℤ) ∣ (∑ U ∈ T.powerset, F U) - g T := invert T g
    omega
  unfold bit
  simp only [e,Nat.even_iff]
  rcases hg T with h|h <;> split <;> omega

theorem covered {j : ℕ} (hg : ∀ T, g T = 0 ∨ g T = 1)
    (hw : ¬(2:ℤ)^j ∣ ∑ T ∈ E.powerset, g T) :
    ∃ F ⊆ spectrum E g, F.Nonempty ∧ F.card + (E \ F.biUnion id).card ≤ j := by
  apply covering E (spectrum E g) (filter_subset _ _)
  rwa [weight,sum_congr (rfl : E.powerset = E.powerset) (fun _ h => value hg (mem_powerset.mp h))]

end LambertVariation.Cube
