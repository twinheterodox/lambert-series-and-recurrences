module

public import PrimeWords.Padding
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
noncomputable section
namespace PrimeWords
open List


variable {α : Type}

/-- The first coordinate names the only depth allowed to keep an extra copy. -/
inductive Tagged (n k : ℕ) : List (ℕ × α) → List α → Prop
  | nil : Tagged n k [] []
  | cons {l : List (ℕ × α)} {s : List α} (j : ℕ) (a : α) (m : ℕ)
      (hm : m = n ∨ (k = j ∧ m = n+1))
      (h : Tagged n k l s) : Tagged n k ((j,a)::l) (replicate m a ++ s)

variable {n k d : ℕ} {l m : List (ℕ × α)} {a b : List α}

theorem Tagged.join (h : Tagged n k l a) (g : Tagged n k m b) :
    Tagged n k (l++m) (a++b) := by
  induction h with
  | nil => exact g
  | cons j x r hr _ ih =>
    rw [cons_append,append_assoc]
    exact .cons j x r hr ih

theorem Pads.tag {s : List α} (h : Pads n s a) (k : ℕ) : Tagged n k (s.map (Prod.mk k)) a := by
  induction h with
  | nil => exact .nil
  | cons x r hr _ ih =>
    rw [map_cons]
    exact .cons k x r (by simp [hr]) ih

theorem standby (n k : ℕ) (l : List (ℕ × α)) : ∃ v, Tagged n k l v := by
  induction l with
  | nil => exact ⟨[],.nil⟩
  | cons j l ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨_,.cons j.1 j.2 n (.inl rfl) ha⟩

variable [DecidableEq α] {ι : Type} {β : Type}

/-- One fixed layout works simultaneously for every case in a finite menu.
It need not be chosen in response to the residual prime factors. -/
theorem universal (d : ℕ) (F : Finset β) (size depth : β → ℕ)
    (rows : β → Finset ι) (res : β → ι → List α) :
    ∃ l : List (ℕ × α), ∀ f ∈ F, ∃ z, ∀ i ∈ rows f,
      ∃ a, Tagged (size f) (depth f) l a ∧ Match d (a++res f i) z := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert f F _ ih =>
    obtain ⟨l,H⟩ := ih
    obtain ⟨v,hv⟩ := standby (size f) (depth f) l
    obtain ⟨m,z,P⟩ := mask_family (rows f) (size f) d (fun i => v++res f i)
    refine ⟨m.map (Prod.mk (depth f)) ++ l,?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · refine ⟨z,fun i hi => ?_⟩
      obtain ⟨a,ha,h⟩ := P i hi
      exact ⟨_,(ha.tag _).join hv,by rw [append_assoc]; exact h⟩
    obtain ⟨x,hx⟩ := H g hg
    obtain ⟨b,hb⟩ := standby (size g) (depth g) (m.map (Prod.mk (depth f)))
    refine ⟨b++x,fun i hi => ?_⟩
    obtain ⟨a,ha,h⟩ := hx i hi
    exact ⟨_,hb.join ha,by rw [append_assoc]; exact h.left b⟩


theorem mask_bounded (ι α : Type) [Finite α] [DecidableEq α] [Fintype ι] (d K N B : ℕ) :
    ∃ l : List (ℕ × α), ∀ k ≤ K, ∀ n ≤ N, ∀ w : ι → List α,
    (∀ i, (w i).length ≤ B) → ∃ z, ∀ i, ∃ a, Tagged n k l a ∧ Match d (a++w i) z := by
  classical
  let W := {l : List α | l.length ≤ B}
  let _ : Fintype W := (List.finite_length_le α B).fintype
  let S := Fin (K+1) × Fin (N+1) × (ι → W)
  obtain ⟨l,H⟩ := universal d (Finset.univ : Finset S) (fun f => f.2.1.val)
    (fun f => f.1.val) (fun _ => Finset.univ) (fun f i => (f.2.2 i).val)
  refine ⟨l,fun k hk n hn w hw => ?_⟩
  let f : S := (⟨k,by omega⟩,⟨n,by omega⟩,fun i => ⟨w i,hw i⟩)
  obtain ⟨z,hz⟩ := H f (Finset.mem_univ _)
  exact ⟨z,fun i => hz i (Finset.mem_univ i)⟩

end PrimeWords
