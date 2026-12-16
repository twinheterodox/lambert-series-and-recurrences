module

public import CoprimeSums.Index

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ} {q : ℕ} {c : ℕ → ℕ → F}

theorem ignored (hq : 0 < q) (n : ℕ) (hn : n ∉ used S q c) :
    lambert σ α S q c n = 0 := by
  unfold lambert
  split
  next h =>
    have hz (i : ℕ) : c n (i%q) = 0 := by
      by_contra he
      exact hn ⟨h,i%q,Nat.mod_lt i hq,he⟩
    simp [block,hz]
  next => rfl

theorem finite_values {a : ℕ → ℂ} {E : Set ℕ} (he : E.Finite)
    (hz : ∀ n ∉ E, a n = 0) (hf : ∀ n, a n ∈ Set.range σ) : (∑' n, a n) ∈ Set.range σ := by
  choose f hf using hf
  rw [tsum_eq_sum (s := he.toFinset) (by simpa using hz)]
  exact ⟨∑ n ∈ he.toFinset, f n,by rw [map_sum]; exact sum_congr rfl fun i _ => hf i⟩

theorem in_range (n : ℕ) : lambert σ α S q c n ∈ Set.range σ := by
  unfold lambert
  split
  · exact ⟨_,rfl⟩
  · exact ⟨0,map_zero σ⟩

theorem finite_shift {a b : ℕ → ℂ} {E : Set ℕ} (he : E.Finite)
    (ha : Summable a) (hb : Summable b)
    (h : ∀ n ∉ E, a n = b n) (hf : ∀ n, a n ∈ Set.range σ) (hg : ∀ n, b n ∈ Set.range σ)
    (hu : (∑' n, a n) ∈ Set.range σ) : (∑' n, b n) ∈ Set.range σ := by
  have hs : (∑' n, (a n - b n)) ∈ Set.range σ := by
    apply finite_values he (fun n hn => sub_eq_zero.mpr (h n hn))
    intro n
    obtain ⟨x,hx⟩ := hf n
    obtain ⟨y,hy⟩ := hg n
    exact ⟨x-y,by rw [map_sub,hx,hy]⟩
  rw [ha.tsum_sub hb] at hs
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hs
  exact ⟨x-y,by rw [map_sub,hx,hy,sub_sub_cancel]⟩

/-- The periodic criterion, expressed over a number field at its specified embedding. -/
theorem periodic [NumberField F] (h : Base σ α) (hq : 0 < q) (hc : (Set.range c).Finite)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) :
    Summable (lambert σ α S q c) ∧
      ((∑' n, lambert σ α S q c n) ∈ Set.range σ ↔ (used S q c).Finite) := by
  have hsum := (Table.change_order h hq hc hp).1
  refine ⟨hsum,?_,fun hu => finite_values hu (ignored hq) in_range⟩
  intro hv
  by_contra hi
  let E := Set.Iic 1 ∪ exceptional S q
  have he : E.Finite := (Set.finite_Iic _).union (exceptional_finite hs q)
  let U := used S q c \ E
  have hi' : U.Infinite := Set.Infinite.sdiff hi he
  have hsub : U ⊆ S := fun n hn => hn.1.1
  have hu : ∀ n ∈ U, 1 < n := fun n hn => lt_of_not_ge (fun hx => hn.2 (.inl hx))
  have hv' (n : ℕ) (hn : n ∈ U) : n.Coprime q := by
    refine Nat.Coprime.of_dvd_right (Nat.dvd_factorial hq le_rfl) ?_
    by_contra hh
    exact hn.2 (.inr ⟨hsub hn,hh⟩)
  refine Table.infinite h hq hc hi' hu (hs.mono hsub) hv' (fun _ hn => hn.1.2) ?_
  have hu' := (Table.change_order h hq hc (fun n hn => hp n (hsub hn))).1
  refine finite_shift he hsum hu' ?_ in_range in_range hv
  intro n hn
  by_cases ha : n ∈ used S q c
  · have hnu : n ∈ U := ⟨ha,hn⟩
    simp only [lambert,ite_eq_left hnu,ite_eq_left (hsub hnu)]
  · have hnu : n ∉ U := fun hh => ha hh.1
    rw [ignored hq n ha]
    simp [lambert,hnu]
end CoprimeSums
