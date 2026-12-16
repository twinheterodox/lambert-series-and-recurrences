module

public import CoprimeSums.Span

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

def divisorTally (S : Set ℕ) (u k : ℕ) :=
  #((Icc 1 k).filter fun n => n ∈ S ∧ n ∣ k ∧ n%4 = u)

def coefficient (S : Set ℕ) (j k : ℕ) :=
  (if k%4 = j%4 then divisorTally S 1 k else 0) +
  (if k%4 = (j+2)%4 then divisorTally S 3 k else 0)

def generating (S : Set ℕ) (x : ℂ) (j k : ℕ) : ℂ := coefficient S j k * (x⁻¹)^k

namespace Wheel

def position (v : ℕ) : ℕ := if v%4 = 0 then 4 else v%4
def slot (a i : ℕ) := position (a*i + if a=1 then 0 else 2)
def test (j n i : ℕ) : F := if slot (n%4) i = j then 1 else 0

theorem slot_mod (n i : ℕ) : slot (n%4) (i%4) = slot (n%4) i := by
  unfold slot position
  rw [Nat.add_mod ((n%4)*(i%4)),Nat.mul_mod_mod,←Nat.add_mod]

theorem slots {n : ℕ} (hn : Odd n) {j : ℕ} (hj : j ∈ Icc 1 4) :
    ∃ i < 4, slot (n%4) i = j := by
  have h := Nat.odd_iff.mp hn
  have hi : n%4 = 1 ∨ n%4 = 3 := by omega
  have hs : ∀ a : ℕ, a = 1 ∨ a = 3 → ∀ j ∈ Icc 1 4, ∃ i ∈ range 4, slot a i = j := by
    intro a ha; rcases ha with rfl|rfl <;> decide
  simpa only [mem_range] using hs _ hi j hj

theorem translate {k n j : ℕ} (hj : j ∈ Icc 1 4) (hn : Odd n) (hd : n ∣ k) :
    test j n (k/n) = (if k%4=j%4 then (if n%4=1 then (1:F) else 0) else 0) +
        (if k%4=(j+2)%4 then (if n%4=3 then 1 else 0) else 0) := by
  have h := Nat.odd_iff.mp hn
  have he : n%4 = 1 ∨ n%4 = 3 := by omega
  have hv := mem_Icc.mp hj
  have hp (v : ℕ) : position v = j ↔ v%4 = j%4 := by unfold position; split <;> omega
  have hm : (n%4*(k/n))%4 = k%4 := by rw [Nat.mod_mul_mod,Nat.mul_div_cancel' hd]
  unfold test slot
  rw [if_congr (hp _) rfl rfl]
  rcases he with he|he
  · have ht : (n%4*(k/n) + if n%4=1 then 0 else 2)%4 = k%4 := by
      rw [ite_eq_left he,add_zero,hm]
    rw [ht]
    simp [he]
  · have ht : ((n%4*(k/n) + if n%4=1 then 0 else 2)%4 = j%4) ↔ k%4=(j+2)%4 := by
      rw [ite_eq_right (show n%4 ≠ 1 by omega),Nat.add_mod,hm]
      omega
    rw [if_congr ht rfl rfl]
    simp [he]

theorem tally (S : Set ℕ) (u k : ℕ) :
    (∑ n ∈ divs S k, if n%4=u then (1:F) else 0) = (divisorTally S u k : F) := by
  rw [sum_boole]
  simp [divisorTally,divs,filter_filter,and_assoc]

theorem at_digit (σ : F →+* ℂ) (α : F) (ho : ∀ n ∈ S, Odd n)
    {j : ℕ} (hj : j ∈ Icc 1 4) (k : ℕ) :
    pieces σ α S (test j) k = generating S (σ α) j k := by
  unfold pieces generating coefficient
  have ht : (∑ n ∈ divs S k, test j n (k/n) : F) =
      ∑ n ∈ divs S k, ((if k%4=j%4 then (if n%4=1 then (1:F) else 0) else 0) +
        (if k%4=(j+2)%4 then (if n%4=3 then 1 else 0) else 0)) :=
    sum_congr rfl fun n hn => translate hj (ho n (mem_filter.mp hn).2.1) (mem_filter.mp hn).2.2
  rw [ht,sum_add_distrib]
  split_ifs <;> simp only [tally, sum_const_zero, map_add, map_natCast, map_zero, Nat.cast_add, Nat.cast_zero]

end Wheel
open Wheel

theorem four_series (h : Base σ α) (ho : ∀ n ∈ S, Odd n)
    {j : ℕ} (hj : j ∈ Icc 1 4) :
    Summable (generating S (σ α) j) ∧
      HasSum (pieces σ α S (test j)) (∑' k, generating S (σ α) j k) := by
  have hf : (Set.range (test j (F := F))).Finite := by
    let a (r : Fin 4) (i : ℕ) : F := if slot r i = j then 1 else 0
    apply (Set.finite_range a).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨⟨n%4,Nat.mod_lt n (by decide)⟩,rfl⟩
  have hh := (Table.change_order h (by decide : 0 < 4) hf (fun n hn => (ho n hn).pos)).2
  have ht : Summable (pieces σ α S (test j)) := by
    unfold pieces
    simpa only [test,slot_mod] using hh.summable
  have he := funext (at_digit σ α ho hj)
  rw [←he]
  exact ⟨ht,ht.hasSum⟩

theorem four_independent [NumberField F] (h : Base σ α) (ho : ∀ n ∈ S, Odd n)
    (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite) (r : F) (a : ℕ → F)
    (he : σ r + ∑ j ∈ Icc 1 4, σ (a j)*(∑' k, generating S (σ α) j k) = 0) :
    r = 0 ∧ ∀ j ∈ Icc 1 4, a j = 0 := by
  refine independent_of_test (Icc 1 4) (fun j => ∑' k, generating S (σ α) j k) r a ?_ he
  rintro ⟨j,hj,ha⟩ hv
  let c (n i : ℕ) := ∑ t ∈ Icc 1 4, a t * test t n i
  have hc : (Set.range c).Finite := by
    apply (Set.finite_range (fun u : Fin 4 => c u)).subset
    rintro _ ⟨n,rfl⟩
    refine ⟨⟨n%4,Nat.mod_lt n (by decide)⟩,?_⟩
    funext i
    simp only [c,test,Nat.mod_mod]
  refine linear_test h (by decide : 0 < 4) (fun n hn => (ho n hn).pos) hs hi (Icc 1 4) test a
    (fun t => ∑' k, generating S (σ α) t k) (fun _ ht => (four_series h ho ht).2) c hc ?_ ?_ hv
  · intro n _ i; simp only [c,test,slot_mod]
  intro n hn
  obtain ⟨i,hi',he'⟩ := slots (ho n hn) hj
  refine ⟨i,hi',?_⟩
  unfold c
  rw [sum_eq_single_of_mem j hj]
  · simpa [test,he'] using ha
  intro t _ ht
  simp [test,he',Ne.symm ht]
end CoprimeSums
